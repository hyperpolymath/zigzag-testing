# SPDX-License-Identifier: MPL-2.0
# Reads traces from harness.exs.
#   elixir triage.exs same   base a [b]     sequences that differ; with b, only where a and b
#                                           show the same first difference (exit 1 if any)
#   elixir triage.exs reach  base           how often each piece of state moves, and each
#                                           action succeeds
#   elixir triage.exs score  base dir labels.tsv codemap.tsv
#        dir holds <id>.a and <id>.b, two launches of each fault; labels.tsv is
#        id, file, line, aspect (from ../triage/label.sh); codemap.tsv is file, first
#        line, last line, aspect
defmodule Triage do
  @order [:Membership, :Media, :Keys, :Messages, :Routing, :Invites, :Moderation]
  # the file whose process holds each column
  @file_of %{room: "rooms/room.ex", room2: "rooms/room.ex", bans: "moderation/bans.ex", saved_bans: "moderation/bans.ex",
    Engine: "media/engine.ex", E2EE: "media/e2ee.ex", KeyRotation: "security/key_rotation.ex", ChannelRouting: "media/channel_routing.ex",
    ScreenShare: "media/screen_share.ex", InstantConnect: "rooms/instant_connect.ex", chat: "chat/message_store.ex"}

  def load(f), do: f |> File.read!() |> :erlang.binary_to_term()

  # ── the owner map ──
  def owner([c | rest]) when c in [:room, :room2], do: if(List.last(rest) in [:voice_state, :is_speaking, :volume], do: :Media, else: :Membership)
  def owner([:Engine | rest]), do: if(List.last(rest) in [:privacy_mode, :default_privacy, :e2ee_enabled], do: :Keys, else: :Media)
  def owner([c | _]), do: %{bans: :Moderation, saved_bans: :Moderation, E2EE: :Keys, KeyRotation: :Keys, ChannelRouting: :Routing, ScreenShare: :Media, InstantConnect: :Invites, chat: :Messages}[c]

  def event_owner(e) do
    cond do
      e == "whisper" -> :Routing
      e == "kicked" or String.starts_with?(e, "moderation:") -> :Moderation
      String.starts_with?(e, "e2ee_") -> :Keys
      String.starts_with?(e, "text") -> :Messages
      String.starts_with?(e, "participant_") -> :Membership
      e == "voice_state_changed" or e == "signal" or String.starts_with?(e, "screen_share_") -> :Media
      true -> raise "event with no owner: #{e}"
    end
  end

  # ── differences ──
  # A recorded map is a sorted list of pairs. Paths stop at the first key only one side has.
  def map?(l), do: is_list(l) and l != [] and Enum.all?(l, &match?({_, _}, &1))
  def paths(p, p, _), do: []
  def paths(p, q, at) do
    if (map?(p) or p == []) and (map?(q) or q == []) do
      {a, b} = {Map.new(p), Map.new(q)}
      for k <- Enum.uniq(Map.keys(a) ++ Map.keys(b)), x <- (case {a, b} do
        {%{^k => v}, %{^k => w}} -> paths(v, w, at ++ [k])
        _ -> [at ++ [k]]
      end), do: x
    else
      [at]
    end
  end

  # nil, or {step, kind, what differs, base step}
  def first(x, y) do
    Enum.zip(x, y) |> Enum.with_index() |> Enum.find_value(fn {{p, q}, i} ->
      cond do
        p == q -> nil
        q[:died] -> {i, :reply, [], p}
        true ->
          state = for {k, v} <- p, k not in [:act, :reply, :events], x <- paths(v, q[k], [k]), do: x
          events = ((p[:events] -- q[:events]) ++ (q[:events] -- p[:events])) |> Enum.map(&elem(&1, 0)) |> Enum.uniq() |> Enum.sort()
          cond do
            state != [] -> {i, :state, Enum.sort(state), p}
            events != [] -> {i, :events, events, p}
            true -> {i, :reply, [], p}
          end
      end
    end)
  end

  # neither launch got past the warm-up: that is then all there is to compare
  def differing(base, %{runs: a, warmup: wa}, %{runs: b, warmup: wb}) when a == %{} and b == %{} do
    case first(base.warmup, wa) do
      nil -> %{}
      d -> %{0 => if(d == first(base.warmup, wb), do: d, else: :unrepeated)}
    end
  end
  def differing(base, a, b) do
    for {s, x} <- base.runs, y = a.runs[s], z = b.runs[s], d = first(x, y), into: %{} do
      {s, if(d == first(x, z), do: d, else: :unrepeated)}
    end
  end

  def owners({_, :state, ps, _}, _), do: ps |> Enum.map(&owner/1) |> Enum.uniq()
  def owners({_, :events, es, _}, _), do: es |> Enum.map(&event_owner/1) |> Enum.uniq()
  def owners({_, :reply, _, p}, aspects), do: [aspects[p[:act]]]

  # the rival: no owner map, only which file's process differs and what most of that file is about
  def by_file({_, :state, ps, _} = _d, _, main), do: ps |> Enum.map(&main[@file_of[hd(&1)]]) |> Enum.uniq()
  def by_file(d, aspects, _), do: owners(d, aspects)

  # named by the most sequences; two may tie, a wider tie is no answer
  def vote(names) do
    f = names |> List.flatten() |> Enum.frequencies()
    top = for {o, n} <- f, n == Enum.max(Map.values(f)), do: o
    if length(top) in 1..2, do: Enum.sort(top), else: []
  end

  def short(f), do: String.replace_prefix(f, "server/lib/burble/", "")
  def next(o), do: Enum.at(@order, rem(Enum.find_index(@order, &(&1 == o)) + 1, length(@order)))
  def rows(f), do: for(l <- File.stream!(f), l = String.trim_trailing(l, "\n"), l != "", not String.starts_with?(l, "#"), do: String.split(l, "\t"))

  def score(base, dir, labels, codemap) do
    main = rows(codemap) |> Enum.group_by(&short(hd(&1))) |> Map.new(fn {f, rs} ->
      n = Enum.reduce(rs, %{}, fn [_, a, b, o], m -> Map.update(m, String.to_atom(o), String.to_integer(b) - String.to_integer(a) + 1, &(&1 + String.to_integer(b) - String.to_integer(a) + 1)) end)
      {f, n |> Enum.max_by(&elem(&1, 1)) |> elem(0)} end)
    all = for [id, file, line, label] <- rows(labels) do
      {pa, pb} = {Path.join(dir, id <> ".a"), Path.join(dir, id <> ".b")}
      label = String.to_atom(label)
      if File.exists?(pa) and File.exists?(pb) do
        diff = differing(base, load(pa), load(pb))
        ds = for {_, d} <- diff, d != :unrepeated, do: d
        kinds = ds |> Enum.map(&elem(&1, 1)) |> Enum.frequencies()
        held = vote(for {_, :state, ps, _} <- ds, do: ps |> Enum.map(&@file_of[hd(&1)]) |> Enum.uniq())
        %{id: id, at: "#{short(file)}:#{line}", label: label, scored: ds != [] and label in @order, live: length(ds),
          once: Enum.count(diff, fn {_, d} -> d == :unrepeated end), kinds: kinds, crossing: held != [] and short(file) not in held,
          answer: vote(Enum.map(ds, &owners(&1, base.aspects))), file: vote(Enum.map(ds, &by_file(&1, base.aspects, main)))}
      else
        %{id: id, at: "#{short(file)}:#{line}", label: label, scored: false, live: "no trace", once: 0, kinds: %{}, crossing: false, answer: [], file: []}
      end
    end
    for r <- all, do: IO.puts(Enum.join([r.id, r.at, r.label, "live=#{r.live}", "once=#{r.once}", inspect(r.kinds), if(r.crossing, do: "crossing", else: "-"),
      "answer=#{Enum.join(r.answer, "+")}", "file=#{Enum.join(r.file, "+")}", cond do not r.scored -> "unscored"; r.label in r.answer -> "HIT"; true -> "miss" end], "\t"))
    sc = Enum.filter(all, & &1.scored); cr = Enum.filter(sc, & &1.crossing); n = length(sc)
    hits = fn rs, f -> Enum.count(rs, &(&1.label in f.(&1))) end
    h = hits.(sc, & &1.answer); hc = hits.(cr, & &1.answer)
    common = sc |> Enum.map(& &1.label) |> Enum.frequencies() |> Map.values() |> Enum.max(fn -> 0 end)
    rot = hits.(sc, fn r -> Enum.map(r.answer, &next/1) end); fl = hits.(sc, & &1.file)
    pass = fn b -> if(b, do: "PASS", else: "FAIL") end
    IO.puts("V1 #{pass.(n >= 12 and length(cr) >= 6)}: #{n} scored, #{length(cr)} crossing")
    IO.puts("V2 #{pass.(n > 0 and 3 * h >= 2 * n)}: #{h} of #{n}, #{Enum.count(sc, &(&1.answer == [&1.label]))} of them sole")
    IO.puts("V3 #{pass.(cr != [] and 2 * hc >= length(cr))}: #{hc} of #{length(cr)} crossing")
    IO.puts("V4 #{pass.(h > common and h > rot)}: commonest label #{common}, rotated map #{rot}")
    IO.puts("V5 #{pass.(h > fl)}: file rule #{fl}")
    for {l, rs} <- Enum.group_by(sc, & &1.label), do: IO.puts("  #{l}: #{hits.(rs, & &1.answer)} of #{length(rs)}")
  end

  # state paths with users, ids and names of things collapsed to *
  def leaf(p), do: Enum.map_join(p, ".", fn k when is_atom(k) -> to_string(k); _ -> "*" end)
  def reach(base) do
    # a crash here is a fault in the harness, or in Burble as it stands
    IO.puts("# actions that crashed: #{Enum.count(for({_, t} <- base.runs, s <- t, s[:reply] == :crashed, do: s))}")
    steps = for {_, t} <- base.runs, do: Enum.zip(t, tl(t))
    moved = for t <- steps, {p, q} <- t, x <- (for {k, v} <- p, k not in [:act, :reply, :events], x <- paths(v, q[k], [k]), do: x) |> Enum.map(&leaf/1) |> Enum.uniq(), do: x
    IO.puts("# steps that move each piece of state")
    for {k, n} <- moved |> Enum.frequencies() |> Enum.sort(), do: IO.puts("#{k}\t#{n}")
    IO.puts("# replies to each action: accepted, of all")
    all = for {_, t} <- base.runs, s <- t, do: {base.aspects[s[:act]], s[:act], ok?(s[:reply])}
    for {{o, a}, rs} <- all |> Enum.group_by(&{elem(&1, 0), elem(&1, 1)}) |> Enum.sort(), do: IO.puts("#{o}\t#{a}\t#{Enum.count(rs, &elem(&1, 2))}\t#{length(rs)}")
    IO.puts("# events")
    for {e, n} <- (for {_, t} <- base.runs, s <- t, {e, _} <- s[:events], do: e) |> Enum.frequencies() |> Enum.sort(), do: IO.puts("#{event_owner(e)}\t#{e}\t#{n}")
  end
  def ok?(:absent), do: false
  def ok?(:already), do: false
  def ok?(:none), do: false
  def ok?(:crashed), do: false
  def ok?({:error, _}), do: false
  def ok?([_ | _] = l), do: Enum.any?(l, &ok?/1)
  def ok?({a, b}), do: ok?(a) or (is_tuple(b) and ok?(b))
  def ok?(_), do: true
end

case System.argv() do
  ["same", x, a] ->
    d = Triage.differing(Triage.load(x), Triage.load(a), Triage.load(a)); IO.puts("#{map_size(Triage.load(a).runs)} sequences, #{map_size(d)} differ")
    for {s, {i, k, w, _}} <- Enum.take(d, 5), do: IO.puts("  #{s}@#{i} #{k} #{inspect(w)}")
    System.halt(if(d == %{}, do: 0, else: 1))
  ["same", x, a, b] ->
    d = Triage.differing(Triage.load(x), Triage.load(a), Triage.load(b)); r = Enum.count(d, fn {_, v} -> v != :unrepeated end)
    IO.puts("#{r} differ in both launches alike, #{map_size(d) - r} otherwise"); System.halt(if(r == 0, do: 0, else: 1))
  ["reach", x] -> Triage.reach(Triage.load(x))
  ["score", x, dir, l, m] -> Triage.score(Triage.load(x), dir, l, m)
end
