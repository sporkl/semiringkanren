open Semiringkanren
open Sk
open Semiringkanren_examples
module Sk_max_add = Array_sk.Make (Semiring_array_nx.Max_add)

let test = test_example Sk_max_add.eval_sk_prgm_maino
let test_weight = test_example_weight Sk_max_add.eval_sk_prgm_maino

let () =
  test "ex_basic" ex_basic ex_basic_res;
  test "ex_trueo" ex_trueo ex_trueo_res;
  test "ex_true_or_false" ex_true_or_false ex_true_or_false_res;
  test "ex_true_and_false" ex_true_and_false ex_true_and_false_res;
  test "ex_noto" ex_noto ex_noto_res;
  test "ex_noto_rev" ex_noto_rev ex_noto_rev_res;
  test "ex_xoro" ex_xoro ex_xoro_res;
  test "ex_xoro_rev" ex_xoro_rev ex_xoro_res;
  test "ex_noto_pair" ex_noto_pair ex_noto_pair_res;
  test "ex_pair" ex_pair ex_pair_res;
  test "ex_succeedo" ex_succeedo ex_succeedo_res;
  test_weight "ex_no_vars_succeed" ex_no_vars_succeed [ (0.0, []) ];
  test "ex_no_vars_fail" ex_no_vars_fail ex_no_vars_fail_res;
  test "ex_multi_vars" ex_multi_vars ex_multi_vars_res;
  test "ex_contra_recursion" ex_contra_recursion ex_contra_recursion_res;
  test "ex_var_has_val_zero" ex_var_has_val_zero ex_var_has_val_zero_res;
  test "ex_var_has_val_one" ex_var_has_val_one ex_var_has_val_one_res;
  test "ex_var_has_val_two" ex_var_has_val_two ex_var_has_val_two_res;
  test "ex_small_transitive_closure" ex_small_transitive_closure
    ex_small_transitive_closure_res;
  test_weight "ex_potential_infinite_loop" ex_potential_infinite_loop
    [ (0.0, []) ];
  test "ex_small_transitive_closure_loop" ex_small_transitive_closure_loop
    ex_small_transitive_closure_loop_res;
  test_weight "ex_coin_flip" ex_coin_flip
    [ (0.5, [ true_adv ]); (0.5, [ false_adv ]) ];
  test "ex_var_avoids_val_zero" ex_var_avoids_val_zero
    ex_var_avoids_val_zero_res;
  test "ex_var_avoids_val_one" ex_var_avoids_val_one ex_var_avoids_val_one_res;
  test "ex_var_avoids_val_two" ex_var_avoids_val_two ex_var_avoids_val_two_res;
  (* test "ex_var_has_val_zero_comp" ex_var_has_val_zero_comp *)
  (*   ex_var_has_val_zero_comp_res; *)
  (* test "ex_var_has_val_one_comp" ex_var_has_val_one_comp *)
  (*   ex_var_has_val_one_comp_res; *)
  (* test "ex_var_has_val_two_comp" ex_var_has_val_two_comp *)
  (*   ex_var_has_val_two_comp_res; *)
  (* test "ex_small_transitive_closure_comp" ex_small_transitive_closure_comp *)
  (*   ex_small_transitive_closure_comp_res; *)
  (* test "ex_small_transitive_closure_loop_comp" *)
  (*   ex_small_transitive_closure_loop_comp *)
  (*   ex_small_transitive_closure_loop_comp_res; *)
  (* test "ex_neqo" ex_neqo ex_neqo_res; *)
  (* test "ex_neqo_big" ex_neqo_big ex_neqo_big_res; *)
  (* test "ex_coerced_unify" ex_coerced_unify ex_coerced_unify_res; *)
  print_endline "Test_array_sk_max_add passed!"
