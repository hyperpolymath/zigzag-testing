# SPDX-License-Identifier: MPL-2.0
# Compares two traces from pilot.exs:  elixir compare.exs trace-a trace-b
[a, b] = for f <- System.argv(), do: f |> File.read!() |> :erlang.binary_to_term()
r = for {{s, x}, {s, y}} <- Enum.zip(a, b), d = Enum.find(Enum.zip(x, y), fn {p, q} -> p != q end), do: (for {{k, p}, {k, q}} <- Enum.zip(elem(d, 0), elem(d, 1)), p != q, do: k)
IO.puts("#{min(length(a), length(b))} sequences, #{length(r)} differ; first differing columns: #{inspect(Enum.frequencies(r))}")
