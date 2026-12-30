# SPDX-License-Identifier: MPL-2.0
# Final harness for Burble (metadatastician/burble at e7c7613). Same method as pilot.exs: one
# action at a time, wait for every process to go quiet, record all state. It adds the actions
# the pilot lacked, survives a faulty build that crashes a process, and names each action.
# Run in Burble's server/ with MIX_ENV=test:  RUNS=300 STEPS=40 OUT=trace mix run harness.exs
ExUnit.start(autorun: false)
# an old trace must not survive a launch that fails
File.rm(System.fetch_env!("OUT"))

# Stands in for the database that keeps bans, which is not running here.
defmodule HarnessBanStore do
  def save_ban(b), do: (:ets.insert(:saved_bans, {{b.server_id, b.user_id}, b}); :ok)
  def delete_ban(s, u), do: (:ets.delete(:saved_bans, {s, u}); :ok)
  def list_bans, do: {:ok, for({_, b} <- :ets.tab2list(:saved_bans), do: b)}
end

defmodule Harness do
  import Phoenix.ChannelTest
  @endpoint BurbleWeb.Endpoint
  alias Burble.Rooms.{Room, RoomManager, InstantConnect}
  alias Burble.Media.{Engine, E2EE, ChannelRouting, ScreenShare}
  alias Burble.Security.KeyRotation
  alias Burble.Chat.MessageStore
  alias Burble.{Moderation, Permissions}
  alias Burble.Moderation.Bans
  @r1 "r1"
  @r2 "r2"
  @users ~w(u1 u2 u3)
  # longer than any launch, so no real timer ever fires
  @hour 3600
  @single [Bans, Engine, E2EE, KeyRotation, ChannelRouting, ScreenShare, InstantConnect]
  @unstarted [ChannelRouting, ScreenShare]

  # {action, how often, aspect that owns its reply}
  @actions [
    {:join, 10, :Membership}, {:leave, 2, :Membership}, {:idle_check, 1, :Membership},
    {:voice, 2, :Media}, {:signal, 1, :Media}, {:session, 3, :Media}, {:session_end, 1, :Media},
    {:audio, 2, :Media}, {:share, 1, :Media}, {:share_stop, 1, :Media}, {:share_gone, 1, :Media},
    {:media_look, 1, :Media},
    {:key, 5, :Keys}, {:seal, 3, :Keys}, {:key_look, 1, :Keys}, {:tick, 1, :Keys}, {:rotate, 1, :Keys},
    {:text, 2, :Messages}, {:typing, 1, :Messages}, {:history, 1, :Messages},
    {:route_open, 1, :Routing}, {:mode, 3, :Routing}, {:group, 2, :Routing}, {:group_join, 2, :Routing},
    {:group_leave, 1, :Routing}, {:priority, 2, :Routing}, {:route_look, 2, :Routing},
    {:route_left, 1, :Routing}, {:whisper, 1, :Routing},
    {:invite, 3, :Invites}, {:redeem, 3, :Invites}, {:confirm, 3, :Invites}, {:reject, 2, :Invites},
    {:invite_due, 1, :Invites}, {:invite_look, 1, :Invites},
    {:kick, 1, :Moderation}, {:ban, 1, :Moderation}, {:unban, 1, :Moderation}, {:mute, 2, :Moderation},
    {:timeout, 1, :Moderation}, {:move, 1, :Moderation}, {:unmute_due, 1, :Moderation},
    {:bans_due, 1, :Moderation}, {:bans_reload, 1, :Moderation}
  ]
  @bag for {a, n, _} <- @actions, _ <- 1..n, do: a

  def aspects, do: Map.new(@actions, fn {a, _, o} -> {a, o} end)

  def boot do
    :ets.new(:saved_bans, [:named_table, :public])
    Application.put_env(:burble, Bans, store: HarnessBanStore)
    ensure()
    # Three crashes in five seconds take the whole server down. A faulty build would then be
    # judged on its first moments only, so here a crashed process is restarted every time.
    :sys.replace_state(Burble.Supervisor, fn s -> 3 = elem(s, 5); put_elem(s, 5, 1_000_000) end)
    # every rotation also starts a real 20 s timer, which a long launch would meet
    :sys.replace_state(KeyRotation, fn s -> Process.cancel_timer(s.timer_ref); %{s | rotation_interval_ms: @hour * 1000} end)
    :persistent_term.put(:pristine, Map.new(@single, &{&1, :sys.get_state(&1)}))
  end

  # a faulty build may have crashed one of these; its supervisor needs a moment
  def ensure(tries \\ 1000) do
    for m <- @unstarted, is_nil(Process.whereis(m)), do: m.start_link([])
    if Enum.all?([MessageStore | @single], &is_map(state(&1))), do: :ok, else: (if(tries == 0, do: raise("a process stayed down")); Process.sleep(1); ensure(tries - 1))
  end

  def reset(chans) do
    for {_, c} <- chans, do: stop(c)
    for s <- [Burble.PeerSupervisor, Burble.CoprocessorSupervisor, Burble.RoomSupervisor], {_, p, _, _} <- DynamicSupervisor.which_children(s), is_pid(p), do: DynamicSupervisor.terminate_child(s, p)
    drained(2000)
    for r <- [@r1, @r2], do: BurbleWeb.Endpoint.unsubscribe("room:" <> r)
    ensure()
    MessageStore.clear_room(@r1)
    :ets.delete_all_objects(Bans); :ets.delete_all_objects(:saved_bans)
    for {m, s} <- :persistent_term.get(:pristine), do: :sys.replace_state(m, fn _ -> s end)
    flush([])
  end

  # a registry forgets a dead process a moment after it dies
  def drained(0), do: raise("registry did not drain")
  def drained(n) do
    if Enum.all?([Burble.RoomRegistry, Burble.PeerRegistry, Burble.CoprocessorRegistry], &(Registry.count(&1) == 0)), do: :ok, else: (Process.sleep(1); drained(n - 1))
  end

  def stop(c) do
    r = Process.monitor(c.channel_pid); Process.unlink(c.channel_pid)
    try do GenServer.stop(c.channel_pid, :shutdown) catch :exit, _ -> :ok end
    receive do {:DOWN, ^r, _, _, _} -> :ok after 2000 -> raise "stuck" end
  end

  def flush(acc), do: (receive do m -> flush([m | acc]) after 0 -> Enum.reverse(acc) end)

  # Also the way to wait: it returns once the process has handled everything sent before.
  def state(p) do
    :sys.get_state(p)
  catch
    :exit, _ -> :down
  end

  # one mailbox turn through every process, three times over, so messages it caused have landed
  def settle(chans) do
    for _ <- 1..String.to_integer(System.get_env("SETTLE", "3"))//1 do
      for {_, c} <- Enum.sort_by(chans, &elem(&1, 0)), do: state(c.channel_pid)
      for {_, p, _, _} <- DynamicSupervisor.which_children(Burble.RoomSupervisor), is_pid(p), do: state(p)
      for m <- @single, do: state(m)
    end
  end

  def norm(%DateTime{} = d), do: {:t, round(DateTime.diff(d, :persistent_term.get(:t0), :millisecond) / 30_000) * 30}
  def norm(%MapSet{} = s), do: {:set, s |> MapSet.to_list() |> Enum.map(&norm/1) |> Enum.sort()}
  def norm(%{__struct__: _} = s), do: norm(Map.from_struct(s))
  def norm(%{} = m), do: m |> Enum.map(fn {k, v} -> {norm(k), if(k in [:last_rotation_latency_us, :timer_ref, :uptime_seconds], do: :any, else: norm(v))} end) |> Enum.sort()
  def norm(l) when is_list(l), do: Enum.map(l, &norm/1)
  def norm(t) when is_tuple(t), do: t |> Tuple.to_list() |> norm() |> List.to_tuple()
  def norm(x) when is_pid(x), do: :pid
  def norm(x) when is_reference(x), do: :ref
  def norm(x) when is_function(x), do: :fun
  def norm(x) when is_binary(x) do
    names = Process.get(:names, %{})
    cond do
      match?({:ok, _, _}, DateTime.from_iso8601(x)) -> {:ok, d, _} = DateTime.from_iso8601(x); norm(d)
      Map.has_key?(names, x) -> names[x]
      Regex.match?(~r/^(group_[0-9a-f]{8}|[0-9a-f]{32}|[A-Z0-9]{6,8})$/, x) -> n = "id#{map_size(names)}"; Process.put(:names, Map.put(names, x, n)); n
      true -> x
    end
  end
  def norm(x), do: x

  def room(id), do: (case Registry.lookup(Burble.RoomRegistry, id) do [{p, _}] -> state(p); [] -> :none end)

  def columns do
    [room: room(@r1), room2: room(@r2), bans: Enum.sort(:ets.tab2list(Bans)), saved_bans: Enum.sort(:ets.tab2list(:saved_bans))]
    |> Kernel.++(Enum.map(@single -- [Bans], &{&1 |> Module.split() |> List.last() |> String.to_atom(), state(&1)}))
    |> Kernel.++(chat: MessageStore.get_messages(@r1, 100))
    |> Enum.map(fn {k, v} -> {k, norm(v)} end)
  end

  def rnd(n), do: :rand.uniform(n) - 1
  def pick(l), do: Enum.at(l, rnd(length(l)))

  def ask(nil, _, _), do: :absent
  def ask(c, ev, p) do
    ref = push(c, ev, p); state(c.channel_pid)
    receive do %Phoenix.Socket.Reply{ref: ^ref, status: s, payload: pl} -> {s, pl} after 0 -> :noreply end
  end

  def b64(byte, n), do: Base.encode64(:binary.copy(<<byte>>, n))
  def epoch, do: (case E2EE.key_set(@r1) do {:ok, %{epoch: e}} -> e; _ -> 0 end)
  def keyed(v), do: (case E2EE.key_set(@r1) do {:ok, %{peers: p}} when map_size(p) > 0 -> pick([v, p |> Map.keys() |> Enum.sort() |> pick()]); _ -> v end)
  def code, do: (case :sys.get_state(InstantConnect).tokens |> Map.values() |> Enum.sort_by(& &1.created_at, DateTime) do [] -> "NONE00"; l -> pick(l).code end)
  def group, do: (case ChannelRouting.list_groups(@r1) do [] -> "none"; l -> l |> Enum.sort_by(&norm(&1.id)) |> pick() |> Map.get(:id) end)
  def perms, do: Permissions.role_template(pick([:admin, :admin, :moderator, :member]))
  # the target is usually someone who is there, or most calls would only be refused
  def target(u) do
    case Room.get_state(@r1) do
      {:ok, %{participants: p}} when map_size(p) > 0 -> pick([u | List.duplicate(p |> Map.keys() |> Enum.sort() |> pick(), 3)])
      _ -> u
    end
  end

  # Each returns {reply, channels}. u acts; c is u's channel, if open; v is somebody else or u.
  def act(:join, u, nil, _, chans) do
    s = socket(BurbleWeb.UserSocket, u, %{user_id: u, display_name: "D" <> u, is_guest: rnd(4) == 0})
    case join(s, BurbleWeb.RoomChannel, "room:" <> @r1, %{}) do
      {:ok, r, ch} -> {{:joined, Map.delete(r, :ice_servers)}, Map.put(chans, u, ch)}
      e -> {e, chans}
    end
  end
  def act(:join, _, _, _, chans), do: {:already, chans}
  def act(:leave, _, nil, _, chans), do: {:absent, chans}
  def act(:leave, u, c, _, chans), do: (stop(c); {:left, Map.delete(chans, u)})
  def act(a, u, c, v, chans), do: {one(a, u, c, v), chans}

  def one(:idle_check, _, _, _) do
    for r <- [@r1, @r2], [{p, _}] <- [Registry.lookup(Burble.RoomRegistry, r)] do
      send(p, :idle_check)
      if state(p) == :down, do: gone(r, 2000)
    end
    :checked
  end
  def one(:voice, _, c, _), do: ask(c, "voice_state", %{"state" => pick(~w(connected muted deafened))})
  def one(:signal, _, c, v), do: ask(c, "signal", %{"to" => v, "type" => "offer", "payload" => "p"})
  def one(:session, _, _, _), do: Engine.create_room_session(@r1, pick([[], [privacy: :standard], [privacy: :turn_only], [privacy: :e2ee], [privacy: :maximum]]))
  def one(:session_end, _, _, _), do: Engine.destroy_room_session(@r1)
  def one(:audio, _, _, v), do: Engine.set_peer_audio(@r1, v, muted: rnd(2) == 0)
  def one(:share, u, _, _), do: ScreenShare.start_share(@r1, u, is_moderator: rnd(3) == 0, constraints: pick([%{}, %{max_height: 9999, max_framerate: 5}]))
  def one(:share_stop, u, _, _), do: ScreenShare.stop_share(@r1, u, is_moderator: rnd(3) == 0)
  def one(:share_gone, u, _, _), do: (if rnd(4) == 0, do: ScreenShare.room_destroyed(@r1), else: ScreenShare.peer_disconnected(@r1, u))
  def one(:media_look, _, _, _), do: {Engine.get_room_health(@r1), ScreenShare.get_share(@r1)}
  def one(:key, _, c, _), do: ask(c, "e2ee_register_key", Map.merge(%{"public_key" => b64(1 + rnd(3), 32)}, pick([%{}, %{}, %{}, %{"identity_key" => b64(9, 32), "signature" => b64(9, 64)}])))
  def one(:seal, _, c, v), do: ask(c, "e2ee_publish_sealed", %{"to" => keyed(v), "epoch" => epoch() + pick([0, 0, 0, 1]), "blob" => Base.encode64("k#{rnd(3)}")})
  def one(:key_look, _, c, _), do: for(e <- ~w(e2ee_key_set e2ee_fetch_sealed e2ee_status), do: ask(c, e, %{}))
  def one(:tick, _, _, _), do: (send(KeyRotation, :rotate_tick); :ticked)
  def one(:rotate, _, _, _), do: {KeyRotation.rotate_now(@r1), KeyRotation.metrics()}
  def one(:text, _, c, _), do: ask(c, "text:send", %{"body" => pick(["m1", "m2", "m3", ""])})
  def one(:typing, _, c, _), do: ask(c, "text:typing", %{})
  def one(:history, _, c, _), do: ask(c, "text:history", %{"limit" => 1 + rnd(3)})
  def one(:route_open, _, _, _), do: (if rnd(5) == 0, do: ChannelRouting.destroy_room(@r1), else: ChannelRouting.init_room(@r1))
  def one(:mode, u, _, v), do: ChannelRouting.set_mode(@r1, u, pick([:broadcast_all, :broadcast_group, {:private, v}, :priority]))
  def one(:group, u, _, v), do: ChannelRouting.create_group(@r1, "g", [u, v])
  def one(:group_join, u, _, _), do: ChannelRouting.join_group(@r1, u, group())
  def one(:group_leave, u, _, _), do: ChannelRouting.leave_group(@r1, u)
  def one(:priority, u, _, _), do: (if rnd(3) == 0, do: ChannelRouting.revoke_priority(@r1, u), else: ChannelRouting.grant_priority(@r1, u))
  def one(:route_look, _, _, _), do: for(w <- @users, do: {ChannelRouting.get_mode(@r1, w), Enum.sort(ChannelRouting.get_recipients(@r1, w, @users))})
  def one(:route_left, u, _, _), do: ChannelRouting.user_left(@r1, u)
  def one(:whisper, _, c, v), do: ask(c, "whisper", %{"to" => v})
  def one(:invite, u, _, _), do: InstantConnect.create_token(u, [room_id: @r1, requires_confirmation: rnd(3) > 0] ++ pick([[], [group_invite: true], [max_uses: 2]]))
  def one(:redeem, _, _, v), do: InstantConnect.redeem(code(), v, v)
  def one(:confirm, _, _, _), do: (with({c, w} <- waiting(), do: InstantConnect.confirm(c, w)))
  def one(:reject, _, _, _), do: (with({c, w} <- waiting(), do: InstantConnect.reject(c, w)))
  # the oldest invite runs out; half the time the regular clearing-out follows
  def one(:invite_due, _, _, _) do
    c = code()
    :sys.replace_state(InstantConnect, fn s -> if s.tokens[c], do: put_in(s, [:tokens, c, :expires_at], DateTime.add(DateTime.utc_now(), -@hour)), else: s end)
    if rnd(2) == 0, do: send(InstantConnect, :cleanup_expired)
    :due
  end
  def one(:invite_look, _, _, _), do: InstantConnect.lookup(code())
  def one(:kick, u, _, _), do: Moderation.kick(u, target(u), @r1, "why", perms())
  def one(:ban, u, _, _), do: Moderation.ban(u, target(u), "default", "why", pick([nil, @hour, @hour, -1]), perms())
  def one(:unban, u, _, v), do: Moderation.unban(u, v, "default", perms())
  def one(:mute, u, _, _), do: Moderation.mute(u, target(u), @r1, pick([nil, @hour, @hour, 0]), perms())
  def one(:timeout, u, _, _), do: Moderation.timeout(u, target(u), @r1, pick([@hour, @hour, @hour, 0]), perms())
  def one(:move, u, _, _), do: Moderation.move(u, target(u), @r1, @r2, perms())
  def one(:unmute_due, u, _, _), do: (send(Engine, {:auto_unmute, target(u), @r1}); :due)
  def one(:bans_due, _, _, _) do
    for {k, %{} = b} <- :ets.tab2list(Bans), b.expires_at, do: :ets.insert(Bans, {k, %{b | expires_at: DateTime.add(DateTime.utc_now(), -@hour)}})
    :due
  end
  def one(:bans_reload, _, _, _), do: (:ets.delete_all_objects(Bans); send(Bans, :load); :reloaded)

  def waiting do
    l = for t <- :sys.get_state(InstantConnect).tokens |> Map.values() |> Enum.sort_by(& &1.created_at, DateTime), w <- t.pending_confirmations |> Map.keys() |> Enum.sort(), do: {t.code, w}
    if l == [], do: :none, else: pick(l)
  end

  def gone(_, 0), do: raise("a stopped room stayed listed")
  def gone(r, n), do: (if Registry.lookup(Burble.RoomRegistry, r) == [], do: :ok, else: (Process.sleep(1); gone(r, n - 1)))

  # channel pushes and broadcasts, and what the server publishes on the two rooms' topics
  def event(%Phoenix.Socket.Message{event: e, payload: p}), do: {e, p}
  def event(%Phoenix.Socket.Broadcast{event: e, payload: p}), do: {e, p}
  def event({:moderation, type, meta}), do: {"moderation:#{type}", meta}
  def event(t) when is_tuple(t) and elem(t, 0) in [:participant_joined, :participant_left, :voice_state_changed, :screen_share_started, :screen_share_stopped], do: {to_string(elem(t, 0)), Tuple.delete_at(t, 0)}
  def event(_), do: nil
  @noise ["sdp_offer", "ice_candidate", "presence_state", "presence_diff"]

  def step(chans) do
    a = pick(@bag); v = pick(@users)
    # whoever acts usually has a channel open, or most requests could not be made
    u = pick(if(a == :join or map_size(chans) == 0 or rnd(4) == 0, do: @users, else: chans |> Map.keys() |> Enum.sort()))
    {r, chans} = try do act(a, u, chans[u], v, chans) catch _, _ -> {:crashed, chans} end
    settle(chans)
    evs = for m <- flush([]), {e, p} <- [event(m)], e not in @noise, do: {e, norm(p)}
    done = [act: a, reply: norm(r), events: Enum.sort(evs)] ++ columns()
    Process.put(:done, [done | Process.get(:done)])
    {done, Map.filter(chans, fn {_, c} -> state(c.channel_pid) != :down end)}
  end

  def run(seed, n) do
    :rand.seed(:exsss, {seed, 1, 1}); Process.put(:names, %{}); Process.put(:done, []); :persistent_term.put(:t0, DateTime.utc_now())
    for r <- [@r1, @r2], do: BurbleWeb.Endpoint.subscribe("room:" <> r)
    # a third of the sequences have a small room, half have media and\n    # half have routing from the start
    if rnd(3) == 0, do: RoomManager.start_room(@r1, max_participants: 2)
    if rnd(2) == 0, do: Engine.create_room_session(@r1)
    if rnd(2) == 0, do: ChannelRouting.init_room(@r1)
    {tr, chans} = Enum.map_reduce(1..n, %{}, fn _, chans -> step(chans) end)
    reset(chans); tr
  end

  # A build so broken that the server goes down ends the launch there, and says so.
  def all(seeds, n) do
    Enum.reduce_while(seeds, [], fn s, acc ->
      try do {:cont, [{s, run(s, n)} | acc]}
      catch k, e -> IO.puts("DIED at sequence #{s}: #{inspect({k, e}) |> String.slice(0, 300)}"); {:halt, [{s, Enum.reverse([[died: true] | Process.get(:done)])} | acc]} end
    end) |> Enum.reverse()
  end
end

defmodule HarnessTest do
  use ExUnit.Case, async: false
  @tag timeout: :infinity
  test "drive" do
    Logger.configure(level: :none); Process.flag(:trap_exit, true)
    {runs, n} = {String.to_integer(System.get_env("RUNS", "300")), String.to_integer(System.get_env("STEPS", "40"))}
    Harness.boot(); {t, tr} = :timer.tc(fn -> Harness.all([0 | Enum.to_list(1..runs)], n) end)
    # sequence 0 is the warm-up: not scored, unless the server never got past it
    File.write!(System.get_env("OUT"), :erlang.term_to_binary(%{aspects: Harness.aspects(), warmup: tr |> hd() |> elem(1), runs: tl(tr) |> Map.new()}))
    IO.puts("dumped #{length(tr) - 1} in #{div(t, 1_000_000)} s")
  end
end
%{failures: f} = ExUnit.run()
if f > 0, do: System.halt(1)
