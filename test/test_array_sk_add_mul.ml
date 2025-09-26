open Semiringkanren
open Sk
open Semiringkanren_examples
module Sk_add_mul = Array_sk.Make (Semiring_array_nx.Add_mul)

(* let test = test_example Sk_add_mul.eval_sk_prgm_maino *)
let test_weight = test_example_weight Sk_add_mul.eval_sk_prgm_maino

let () =
  test_weight "ex_coin_flip" ex_coin_flip
    [ (0.5, [ true_adv ]); (0.5, [ false_adv ]) ];
  test_weight "ex_infinite_coin_flip" ex_infinite_coin_flip [ (1.0, []) ];
  print_endline "Test_array_sk_add_mul passed!"
