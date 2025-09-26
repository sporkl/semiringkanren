open Semiringkanren
module Sk_max_add = Array_sk.Make (Semiring_array_nx.Max_add)
module Sk_add_mul = Array_sk.Make (Semiring_array_nx.Add_mul)
module Sk_max_min = Array_sk.Make (Semiring_array_nx.Max_min)
module Sat_sk = Sat_sk
