open Semiringkanren

(* open Sk *)
open Semiringkanren_examples

let test = test_example (Sat_sk.sat_eval_sk_prgm_maino 5)
(* let test_partial = test_example_partial (Sat_sk.sat_eval_sk_prgm_maino 5) *)

let () =
  Printexc.record_backtrace true;
  test "ex_basic" ex_basic ex_basic_res;
  test "ex_trueo" ex_trueo ex_trueo_res;
  test "ex_true_or_false" ex_true_or_false ex_true_or_false_res;
  test "ex_true_and_false" ex_true_and_false ex_true_and_false_res;
  test "ex_pair" ex_pair ex_pair_res;
  test "ex_no_vars_succeed" ex_no_vars_succeed ex_no_vars_succeed_res;
  test "ex_contra_recursion" ex_contra_recursion ex_contra_recursion_res;
  (* test "ex_var_has_val_zero" ex_var_has_val_zero ex_var_has_val_zero_res; *)
  (* test "ex_var_has_val_one" ex_var_has_val_one ex_var_has_val_one_res; *)
  (* test "ex_var_has_val_two" ex_var_has_val_two ex_var_has_val_two_res; *)
  (* test "ex_small_transitive_closure" ex_small_transitive_closure *)
  (*   ex_small_transitive_closure_res; *)
  (* test "ex_small_transitive_closure_loop" ex_small_transitive_closure_loop *)
  (*   ex_small_transitive_closure_loop_res; *)
  (* test "ex_small_transitive_closure_loop_fail" *)
  (*   ex_small_transitive_closure_loop_fail *)
  (*   ex_small_transitive_closure_loop_fail_res; *)
  (* test "ex_coerced_unify" ex_coerced_unify ex_coerced_unify_res; *)
  (* test_partial "ex_sudoku_4x4" ex_sudoku_4x4 ex_sudoku_4x4_res_partial; *)
  print_endline "Test_sat_sk passed!"
