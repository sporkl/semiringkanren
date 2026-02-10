open Semiringkanren
(* open Sk *)
open Semiringkanren_examples
module Sk_max_add = Array_sk.Make (Semiring_array_nx.Max_add)

let test = test_example Sk_max_add.eval_sk_prgm_maino
let test_weight = test_example_weight Sk_max_add.eval_sk_prgm_maino

let () =
  Printexc.record_backtrace true;
  test "ex_basic" ex_basic ex_basic_res;
  test "ex_poly_sameo_bool" ex_poly_sameo_bool ex_poly_sameo_bool_res;
  test "ex_poly_sameo_nat" ex_poly_sameo_nat ex_poly_sameo_nat_res;
  test "ex_poly_samo_unit" ex_poly_sameo_unit ex_poly_sameo_unit_res;
  test "ex_poly_diffo_nat" ex_poly_diffo_nat ex_poly_diffo_nat_res;
  test "ex_poly_diffo_unit" ex_poly_diffo_unit ex_poly_diffo_unit_res;
  test "ex_poly_swap" ex_poly_swap ex_poly_swap_res;
  test "ex_poly_swap_double" ex_poly_swap_double ex_poly_swap_double_res;
  test "ex_poly_xoro" ex_poly_xoro ex_poly_xoro_res;
  test "ex_poly_rotate_left" ex_poly_rotate_left ex_poly_rotate_left_res;
  test_weight "ex_poly_fresh_sum_bool" ex_poly_fresh_sum_bool ex_poly_fresh_sum_bool_res_max_add;
  test_weight "ex_poly_fresh_sum2_bool" ex_poly_fresh_sum2_bool ex_poly_fresh_sum_bool_res_max_add;
  test "ex_option_is_none" ex_option_is_none ex_option_is_none_res;
  test "ex_rotationally_equivalent" ex_rotationally_equivalent ex_rotationally_equivalent_res;
  print_endline "Test_array_sk_max_add_poly passed!"
