# SPDX-License-Identifier: MPL-2.0
# Pilot harness for Burble (metadatastician/burble at e7c7613). Drives one room through its
# real channel, and moderation by direct call, one action at a time. Writes every state
# column after every step. A second room exists only as somewhere to be moved to.
# Run in Burble's server/ with MIX_ENV=test:  RUNS=150 STEPS=40 OUT=trace mix run pilot.exs
ExUnit.start(autorun: false)
# an old trace must not survive a launch that fails
File.rm(System.fetch_env!("OUT"))
# Stands in for the database that keeps bans, which is not running here.
defmodule PilotBanStore do
  def save_ban(b), do: (:ets.insert(:pilot_bans, {{b.server_id, b.user_id}, b}); :ok)
  def delete_ban(s, u), do: (:ets.delete(:pilot_bans, {s, u}); :ok)
  def list_bans, do: {:ok, for({_, b} <- :ets.tab2list(:pilot_bans), do: b)}
end
defmodule Pilot do
  import Phoenix.ChannelTest
  @endpoint BurbleWeb.Endpoint
  alias Burble.Rooms.{Room, InstantConnect}
  alias Burble.Media.{Engine, E2EE, ChannelRouting, ScreenShare}
  alias Burble.Security.KeyRotation
  alias Burble.Chat.MessageStore
  alias Burble.{Moderation, Permissions}
  alias Burble.Moderation.Bans
  @room "r1"
  @room2 "r2"
  # longer than any launch, so no real timer ever fires
  @hour 3600
  @users ~w(u1 u2 u3)
  @single [Bans, Engine, E2EE, KeyRotation, ChannelRouting, ScreenShare, InstantConnect]

  def boot do
    :ets.new(:pilot_bans, [:named_table, :public])
    Application.put_env(:burble, Bans, store: PilotBanStore)
    for m <- [ChannelRouting, ScreenShare, InstantConnect], do: (case m.start_link([]) do {:ok, _} -> :ok; {:error, {:already_started, _}} -> :ok end)
    :persistent_term.put(:pristine, Map.new(@single, &{&1, :sys.get_state(&1)}))
  end

  def reset(chans) do
    for {_, c} <- chans, do: stop(c)
    for s <- [Burble.PeerSupervisor, Burble.CoprocessorSupervisor, Burble.RoomSupervisor], {_, p, _, _} <- DynamicSupervisor.which_children(s), is_pid(p), do: DynamicSupervisor.terminate_child(s, p)
    drained(2000)
    BurbleWeb.Endpoint.unsubscribe("room:" <> @room)
    MessageStore.clear_room(@room)
    :ets.delete_all_objects(Bans); :ets.delete_all_objects(:pilot_bans)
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
    if Process.alive?(c.channel_pid), do: GenServer.stop(c.channel_pid, :shutdown)
    receive do {:DOWN, ^r, _, _, _} -> :ok after 2000 -> raise "stuck" end
  end

  def flush(acc), do: (receive do m -> flush([m | acc]) after 0 -> Enum.reverse(acc) end)

  # one mailbox turn through every process, twice over, so messages it caused have landed
  def settle(chans) do
    for _ <- 1..String.to_integer(System.get_env("SETTLE", "3"))//1 do
      for {_, c} <- Enum.sort_by(chans, &elem(&1, 0)), do: alive?(c)
      for {_, p, _, _} <- DynamicSupervisor.which_children(Burble.RoomSupervisor), is_pid(p), do: :sys.get_state(p)
      for m <- @single, do: :sys.get_state(m)
    end
  end

  # a kick or a ban closes the channel; this returns once it has closed
  def alive?(c) do
    :sys.get_state(c.channel_pid); true
  catch
    :exit, _ -> false
  end

  def norm(%DateTime{} = d), do: {:t, round(DateTime.diff(d, :persistent_term.get(:t0), :millisecond) / 30_000) * 30}
  def norm(%MapSet{} = s), do: {:set, s |> MapSet.to_list() |> Enum.map(&norm/1) |> Enum.sort()}
  def norm(%{__struct__: _} = s), do: norm(Map.from_struct(s))
  def norm(%{} = m), do: m |> Enum.map(fn {k, v} -> {norm(k), if(k in [:last_rotation_latency_us, :timer_ref], do: :any, else: norm(v))} end) |> Enum.sort()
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

  def room(id), do: (case Room.get_state(id) do {:ok, _} -> [{p, _}] = Registry.lookup(Burble.RoomRegistry, id); :sys.get_state(p); e -> e end)

  def columns do
    [room: room(@room), room2: room(@room2), bans: Enum.sort(:ets.tab2list(Bans)), saved_bans: Enum.sort(:ets.tab2list(:pilot_bans))] ++ Enum.map(@single, &{&1 |> Module.split() |> List.last() |> String.to_atom(), :sys.get_state(&1)}) ++ [chat: MessageStore.get_messages(@room, 100)]
    |> Enum.map(fn {k, v} -> {k, norm(v)} end)
  end

  def rnd(n), do: :rand.uniform(n) - 1
  def pick(l), do: Enum.at(l, rnd(length(l)))

  def act(st) do
    u = pick(@users); v = pick(@users); c = st.chans[u]
    ask = fn ev, p -> if c do ref = push(c, ev, p); :sys.get_state(c.channel_pid); receive do %Phoenix.Socket.Reply{ref: ^ref, status: s, payload: pl} -> {s, pl} after 0 -> :noreply end else :absent end end
    perms = Permissions.role_template(pick([:admin, :admin, :moderator, :member]))
    k = rnd(28)
    case k do
      x when x in 0..3 ->
        if c, do: {:already, st}, else: (
          s = socket(BurbleWeb.UserSocket, u, %{user_id: u, display_name: "D" <> u, is_guest: false})
          case subscribe_and_join(s, BurbleWeb.RoomChannel, "room:" <> @room, %{}) do
            {:ok, r, ch} -> {{:joined, Map.delete(r, :ice_servers)}, put_in(st, [:chans, u], ch)}
            e -> {e, st}
          end)
      4 -> if c, do: (stop(c); {:left, %{st | chans: Map.delete(st.chans, u)}}), else: {:absent, st}
      5 -> {ask.("voice_state", %{"state" => pick(~w(connected muted deafened))}), st}
      6 -> {ask.("text:send", %{"body" => "m#{rnd(9)}"}), st}
      7 -> {ask.("e2ee_register_key", %{"public_key" => Base.encode64(:binary.copy(<<1 + rnd(3)>>, 32))}), st}
      x when x in 8..9 ->
        ep = case E2EE.key_set(@room) do {:ok, %{epoch: e}} -> e; _ -> 0 end
        {ask.("e2ee_publish_sealed", %{"to" => v, "epoch" => ep, "blob" => Base.encode64("k#{rnd(3)}")}), st}
      10 -> send(KeyRotation, :rotate_tick); {:tick, st}
      11 -> {Engine.create_room_session(@room, privacy: pick([:turn_only, :e2ee])), st}
      12 -> {Engine.set_peer_audio(@room, u, muted: rnd(2) == 0), st}
      13 -> {ChannelRouting.init_room(@room), st}
      14 -> {ChannelRouting.set_mode(@room, u, pick([:broadcast, :whisper, :priority])), st}
      15 -> r = ChannelRouting.create_group(@room, "g", [u, v]); {r, st}
      16 -> {ScreenShare.start_share(@room, u, []), st}
      17 -> {ScreenShare.stop_share(@room, u, []), st}
      18 -> {InstantConnect.create_token(u, room_id: @room, requires_confirmation: rnd(2) == 0) , st}
      19 -> code = :sys.get_state(InstantConnect).tokens |> Map.values() |> Enum.sort_by(& &1.created_at, DateTime) |> List.first()
            {if(code, do: InstantConnect.redeem(code.code, v, v), else: :none), st}
      20 -> {Moderation.kick(u, v, @room, "why", perms), st}
      21 -> {Moderation.ban(u, v, "default", "why", pick([nil, @hour]), perms), st}
      22 -> {Moderation.unban(u, v, "default", perms), st}
      23 -> {Moderation.mute(u, v, @room, pick([nil, @hour, 0]), perms), st}
      24 -> {Moderation.timeout(u, v, @room, @hour, perms), st}
      25 -> {Moderation.move(u, v, @room, @room2, perms), st}
      26 -> send(Engine, {:auto_unmute, v, @room}); {:unmute_due, st}
      27 -> # either the timed bans have run out, or the list restarts and is read back
            if rnd(2) == 0 do
              for {k, %{} = b} <- :ets.tab2list(Bans), b.expires_at, do: :ets.insert(Bans, {k, %{b | expires_at: DateTime.add(DateTime.utc_now(), -@hour)}})
              {:bans_run_out, st}
            else
              :ets.delete_all_objects(Bans); send(Bans, :load); {:bans_reloaded, st}
            end
    end
  end

  def keep?(%Phoenix.Socket.Message{event: e}), do: e not in ["sdp_offer", "ice_candidate", "presence_state", "presence_diff"]
  def keep?(%Phoenix.Socket.Broadcast{event: e}), do: e not in ["presence_diff"]
  def keep?({:moderation, _, _}), do: true
  def keep?(_), do: false
  def ev({:moderation, type, meta}), do: {"moderation:#{type}", norm(meta)}
  def ev(%{event: e, payload: p}), do: {e, norm(p)}

  def run(seed, n) do
    :rand.seed(:exsss, {seed, 1, 1}); Process.put(:names, %{}); :persistent_term.put(:t0, DateTime.utc_now())
    {tr, st} = Enum.map_reduce(1..n, %{chans: %{}}, fn _, st ->
      {r, st} = act(st); settle(st.chans)
      st = %{st | chans: Map.filter(st.chans, fn {_, c} -> alive?(c) end)}
      evs = flush([]) |> Enum.filter(&keep?/1) |> Enum.map(&ev/1) |> Enum.sort()
      {[reply: norm(r), events: evs] ++ columns(), st} end)
    reset(st.chans); tr
  end
end
defmodule PilotTest do
use ExUnit.Case, async: false
@tag timeout: :infinity
test "replay" do
Logger.configure(level: :none); Process.flag(:trap_exit, true)
{runs, n} = {String.to_integer(System.get_env("RUNS", "20")), String.to_integer(System.get_env("STEPS", "40"))}
Pilot.boot(); Pilot.run(999, 5)
tr = for s <- 1..runs, do: {s, Pilot.run(s, n)}
File.write!(System.get_env("OUT"), :erlang.term_to_binary(tr)); IO.puts("dumped #{runs}")
end
end
%{failures: f} = ExUnit.run()
if f > 0, do: System.halt(1)
