# SPDX-License-Identifier: MPL-2.0
# Compares two traces from pilot.exs:  elixir compare.exs [--common] trace-a trace-b
# Exit 0: no sequence differs. 1: some do. 2: the traces are not of the same runs.
# --common compares only the seeds both traces hold, for launches of unequal length.
{common?, files} = {"--common" in System.argv(), System.argv() -- ["--common"]}
[a, b] = for f <- files, do: f |> File.read!() |> :erlang.binary_to_term() |> Map.new()
seeds = for s <- Enum.sort(Map.keys(a)), is_map_key(b, s), do: s

if seeds == [] or (not common? and Map.keys(a) != Map.keys(b)) do
  IO.puts("not comparable: #{map_size(a)} and #{map_size(b)} sequences, #{length(seeds)} seeds in both")
  System.halt(2)
end

if Enum.any?(seeds, &(length(a[&1]) != length(b[&1]))) do
  IO.puts("not comparable: some sequence has a different number of steps")
  System.halt(2)
end

first =
  for s <- seeds, {x, y} = Enum.find(Enum.zip(a[s], b[s]), {[], []}, fn {p, q} -> p != q end), x != y do
    if Keyword.keys(x) != Keyword.keys(y), do: raise("columns differ in kind")
    for {{k, p}, {k, q}} <- Enum.zip(x, y), p != q, do: k
  end

IO.puts("#{length(seeds)} sequences, #{length(first)} differ; first differing columns: #{inspect(Enum.frequencies(first))}")
System.halt(if(first == [], do: 0, else: 1))
