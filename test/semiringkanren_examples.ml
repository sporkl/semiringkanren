open Semiringkanren
open Sk

(* examples *)

let ex_basic =
  [
    (* expected: Left Sole *)
    {
      name = "maino";
      args = [ ("x", Sum (Unit, Unit)) ];
      body = Eqo (Var ("x", Sum (Unit, Unit)), Left Sole);
    };
  ]

let ex_basic_res = [ [ Left Sole ] ]

let falseo =
  {
    name = "falseo";
    args = [ ("x", bool_adt) ];
    body = falseo (Var ("x", bool_adt));
  }

let trueo =
  {
    name = "trueo";
    args = [ ("x", bool_adt) ];
    body = trueo (Var ("x", bool_adt));
  }

let ex_trueo =
  [
    (* expected: true_adv *)
    trueo;
    {
      name = "maino";
      args = [ ("x", bool_adt) ];
      body = Rel ("trueo", [ ("x", bool_adt) ]);
    };
  ]

let ex_trueo_res = [ [ true_adv ] ]

let ex_true_or_false =
  [
    (* expected: true_adv and false_adv *)
    trueo;
    falseo;
    {
      name = "maino";
      args = [ ("x", bool_adt) ];
      body =
        disj
          [
            Rel ("trueo", [ ("x", bool_adt) ]);
            Rel ("falseo", [ ("x", bool_adt) ]);
          ];
    };
  ]

let ex_true_or_false_res = [ [ true_adv ]; [ false_adv ] ]

let ex_true_and_false =
  [
    (* expected: no solution *)
    trueo;
    falseo;
    {
      name = "maino";
      args = [ ("x", bool_adt) ];
      body =
        conj
          [
            Rel ("trueo", [ ("x", bool_adt) ]);
            Rel ("falseo", [ ("x", bool_adt) ]);
          ]
    };
  ]

let ex_true_and_false_res = []

let noto =
  {
    (* expects trueo and falseo to also be rels *)
    name = "noto";
    args = [ ("x", bool_adt); ("y", bool_adt) ];
    body =
      disj
        [
          conj
            [
              Rel ("falseo", [ ("x", bool_adt) ]);
              Rel ("trueo", [ ("y", bool_adt) ]);
            ];
          conj
            [
              Rel ("trueo", [ ("x", bool_adt) ]);
              Rel ("falseo", [ ("y", bool_adt) ]);
            ];
        ];
  }

let sameo =
  {
    (* expects trueo and falseo to also be rels *)
    name = "sameo";
    args = [ ("x", bool_adt); ("y", bool_adt) ];
    body =
      disj
        [
          conj
            [
              Rel ("trueo", [ ("x", bool_adt) ]);
              Rel ("trueo", [ ("y", bool_adt) ]);
            ];
          conj
            [
              Rel ("falseo", [ ("x", bool_adt) ]);
              Rel ("falseo", [ ("y", bool_adt) ]);
            ];
        ];
  }

let ex_noto =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    {
      name = "maino";
      args = [ ("o", bool_adt) ];
      body =
        Fresh
          ( ("temp", bool_adt),
            conj
              [
                Rel ("falseo", [ ("temp", bool_adt) ]);
                Rel ("noto", [ ("temp", bool_adt); ("o", bool_adt) ]);
              ] );
    };
  ]

let ex_noto_res = [ [ true_adv ] ]

let ex_noto_rev =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    {
      name = "maino";
      args = [ ("o", bool_adt) ];
      body =
        Fresh
          ( ("temp", bool_adt),
            conj
              [
                Rel ("falseo", [ ("temp", bool_adt) ]);
                Rel ("noto", [ ("temp", bool_adt); ("o", bool_adt) ]);
              ] );
    };
  ]

let ex_noto_rev_res = [ [ true_adv ] ]

let xoro =
  {
    (* expects trueo, falseo, noto, sameo to be rels *)
    name = "xoro";
    args = [ ("x", bool_adt); ("y", bool_adt); ("o", bool_adt) ];
    body =
      disj
        [
          conj
            [
              Rel ("noto", [ ("x", bool_adt); ("y", bool_adt) ]);
              Rel ("trueo", [ ("o", bool_adt) ]);
            ];
          conj
            [
              Rel ("sameo", [ ("x", bool_adt); ("y", bool_adt) ]);
              Rel ("falseo", [ ("o", bool_adt) ]);
            ];
        ];
  }

let ex_xoro =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    sameo;
    xoro;
    {
      name = "maino";
      args = [ ("o", bool_adt) ];
      body =
        Fresh
          ( ("x", bool_adt),
            Fresh
              ( ("y", bool_adt),
                conj
                  [
                    Rel ("falseo", [ ("x", bool_adt) ]);
                    Rel ("trueo", [ ("y", bool_adt) ]);
                    Rel
                      ( "xoro",
                        [ ("x", bool_adt); ("y", bool_adt); ("o", bool_adt) ] );
                  ] ) );
    };
  ]

let ex_xoro_res = [ [ true_adv ] ]

let ex_xoro_rev =
  [
    (* expected: true_adv *)
    trueo;
    falseo;
    noto;
    sameo;
    xoro;
    {
      name = "maino";
      args = [ ("o", bool_adt) ];
      body =
        Fresh
          ( ("x", bool_adt),
            Fresh
              ( ("y", bool_adt),
                conj
                  [
                    Rel ("falseo", [ ("x", bool_adt) ]);
                    Rel ("trueo", [ ("y", bool_adt) ]);
                    Rel
                      ( "xoro",
                        [ ("o", bool_adt); ("y", bool_adt); ("x", bool_adt) ] );
                  ] ) );
    };
  ]

let ex_xoro_rev_res = [ [ true_adv ] ]

let ex_noto_pair =
  [
    (* expected: Pair (true_adv, false_adv) and Pair (false_adv, true_adv) *)
    trueo;
    falseo;
    noto;
    {
      name = "maino";
      args = [ ("o", Prod (bool_adt, bool_adt)) ];
      body =
        Fresh
          ( ("x", bool_adt),
            Fresh
              ( ("y", bool_adt),
                conj
                  [
                    pairo
                      (Var ("o", Prod (bool_adt, bool_adt)))
                      (Var ("x", bool_adt))
                      (Var ("y", bool_adt));
                    Rel ("noto", [ ("x", bool_adt); ("y", bool_adt) ]);
                  ] ) );
    };
  ]

let ex_noto_pair_res =
  [ [ Pair (true_adv, false_adv) ]; [ Pair (false_adv, true_adv) ] ]

let ex_pair =
  [
    {
      name = "maino";
      args = [ ("o", Prod (bool_adt, bool_adt)) ];
      body =
        Fresh
          ( ("temp", bool_adt),
            pairo
              (Var ("o", Prod (bool_adt, bool_adt)))
              (Var ("temp", bool_adt))
              (Var ("temp", bool_adt)) );
    };
  ]

let ex_pair_res =
  [ [ Pair (true_adv, true_adv) ]; [ Pair (false_adv, false_adv) ] ]

let succeedo = { name = "succeedo"; args = []; body = Succeed }
let failo = { name = "failo"; args = []; body = Fail }

let ex_succeedo =
  [
    succeedo;
    {
      name = "maino";
      args = [ ("o", Prod (bool_adt, bool_adt)) ];
      body = Rel ("succeedo", []);
    };
  ]

let ex_succeedo_res =
  [
    [ Pair (true_adv, true_adv) ];
    [ Pair (true_adv, false_adv) ];
    [ Pair (false_adv, true_adv) ];
    [ Pair (false_adv, false_adv) ];
  ]

let ex_no_vars_succeed =
  [
    (* expected: 1 *)
    succeedo;
    { name = "maino"; args = []; body = Rel ("succeedo", []) };
  ]

let ex_no_vars_succeed_res = [ [] ]

let ex_no_vars_fail =
  [
    (* expected: 0 *)
    failo;
    { name = "maino"; args = []; body = Rel ("failo", []) };
  ]

let ex_no_vars_fail_res = []

let ex_multi_vars =
  [
    (* expected: 2 x 2 identity matrix *)
    trueo;
    falseo;
    sameo;
    {
      name = "maino";
      args = [ ("x", bool_adt); ("y", bool_adt) ];
      body = Rel ("sameo", [ ("x", bool_adt); ("y", bool_adt) ]);
    };
  ]

let ex_multi_vars_res = [ [ true_adv; true_adv ]; [ false_adv; false_adv ] ]

let ex_contra_recursion =
  [
    (* not sure what this should return, depends on how init rels *)
    trueo;
    falseo;
    noto;
    {
      name = "maino";
      args = [ ("o", bool_adt) ];
      body =
        Fresh
          ( ("temp", bool_adt),
            Conj
              ( Rel ("maino", [ ("temp", bool_adt) ]),
                Rel ("noto", [ ("temp", bool_adt); ("o", bool_adt) ]) ) );
    };
  ]

(* TODO: ex_contra_recursion_res *)
let ex_contra_recursion_res = []

let ex_var_has_val_zero =
  [
    {
      name = "maino";
      args = [ ("o", nat_adt 3) ];
      body = Eqo (Var ("o", nat_adt 3), nat_adv 3 0);
    };
  ]

let ex_var_has_val_zero_res = [ [ Left Sole ] ]

let ex_var_has_val_one =
  [
    {
      name = "maino";
      args = [ ("o", nat_adt 3) ];
      body = Eqo (Var ("o", nat_adt 3), nat_adv 3 1);
    };
  ]

let ex_var_has_val_one_res = [ [ Right (Left Sole) ] ]

let ex_var_has_val_two =
  [
    {
      name = "maino";
      args = [ ("o", nat_adt 3) ];
      body = Eqo (Var ("o", nat_adt 3), nat_adv 3 2);
    };
  ]

let ex_var_has_val_two_res = [ [ Right (Right Sole) ] ]

let ex_small_transitive_closure =
  [
    {
      name = "grapho";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        Disj
          ( Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 0),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 1) ),
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 1),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 2) ) );
    };
    {
      name = "connecto";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        Disj
          ( Rel ("grapho", [ ("x", nat_adt 3); ("y", nat_adt 3) ]),
            Fresh
              ( ("intermed", nat_adt 3),
                Conj
                  ( Rel
                      ("connecto", [ ("x", nat_adt 3); ("intermed", nat_adt 3) ]),
                    Rel
                      ("connecto", [ ("intermed", nat_adt 3); ("y", nat_adt 3) ])
                  ) ) );
    };
    {
      name = "maino";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body = Rel ("connecto", [ ("x", nat_adt 3); ("y", nat_adt 3) ]);
    };
  ]

let ex_small_transitive_closure_res =
  [
    [ nat_adv 3 0; nat_adv 3 1 ];
    [ nat_adv 3 1; nat_adv 3 2 ];
    [ nat_adv 3 0; nat_adv 3 2 ];
  ]

let ex_potential_infinite_loop =
  [ { name = "maino"; args = []; body = Disj (Succeed, Rel ("maino", [])) } ]

let ex_potential_infinite_loop_res = [ [] ]

let ex_small_transitive_closure_loop =
  [
    {
      name = "grapho";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        disj
          [
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 0),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 1) );
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 1),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 2) );
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 2),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 0) );
          ];
    };
    {
      name = "connecto";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        Disj
          ( Rel ("grapho", [ ("x", nat_adt 3); ("y", nat_adt 3) ]),
            Fresh
              ( ("intermed", nat_adt 3),
                Conj
                  ( Rel
                      ("connecto", [ ("x", nat_adt 3); ("intermed", nat_adt 3) ]),
                    Rel
                      ("connecto", [ ("intermed", nat_adt 3); ("y", nat_adt 3) ])
                  ) ) );
    };
    {
      name = "maino";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body = Rel ("connecto", [ ("x", nat_adt 3); ("y", nat_adt 3) ]);
    };
  ]

let ex_small_transitive_closure_loop_res =
  [
    [ nat_adv 3 0; nat_adv 3 0 ];
    [ nat_adv 3 0; nat_adv 3 1 ];
    [ nat_adv 3 0; nat_adv 3 2 ];
    [ nat_adv 3 1; nat_adv 3 0 ];
    [ nat_adv 3 1; nat_adv 3 1 ];
    [ nat_adv 3 1; nat_adv 3 2 ];
    [ nat_adv 3 2; nat_adv 3 0 ];
    [ nat_adv 3 2; nat_adv 3 1 ];
    [ nat_adv 3 2; nat_adv 3 2 ];
  ]

let ex_small_transitive_closure_loop_fail =
  [
    {
      name = "grapho";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        disj
          [
            (* 0 and 1 have a loop, 1 is connected to 2 *)
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 0),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 1) );
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 1),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 0) );
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 1),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 2) );
          ];
    };
    {
      name = "connecto";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        Disj
          ( Rel ("grapho", [ ("x", nat_adt 3); ("y", nat_adt 3) ]),
            Fresh
              ( ("intermed", nat_adt 3),
                Conj
                  ( Rel
                      ("connecto", [ ("x", nat_adt 3); ("intermed", nat_adt 3) ]),
                    Rel
                      ("connecto", [ ("intermed", nat_adt 3); ("y", nat_adt 3) ])
                  ) ) );
    };
    {
      name = "maino";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        (* test if 2 is connected to 0, should fail *)
        Conj
          ( Rel ("connecto", [ ("x", nat_adt 3); ("y", nat_adt 3) ]),
            Conj
              ( Eqo (Var ("x", nat_adt 3), nat_adv 3 2),
                Eqo (Var ("y", nat_adt 3), nat_adv 3 0) ) );
    };
  ]

let ex_small_transitive_closure_loop_fail_res = []

let ex_coin_flip =
  [
    {
      name = "maino";
      args = [ ("o", bool_adt) ];
      body =
        Disj
          ( Conj (Factor 0.5, Eqo (Var ("o", bool_adt), true_adv)),
            Conj (Factor 0.5, Eqo (Var ("o", bool_adt), false_adv)) );
    };
  ]

let ex_coin_flip_res = [ ([ true_adv ], [ false_adv ]) ]

let ex_infinite_coin_flip =
  [
    {
      name = "maino";
      args = [];
      body = Disj (Factor 0.5, Conj (Factor 0.5, Rel ("maino", [])));
    };
  ]

let ex_infinite_coin_flip_res = []

let ex_var_avoids_val_zero =
  [
    {
      name = "maino";
      args = [ ("o", nat_adt 3) ];
      body = Neqo (Var ("o", nat_adt 3), nat_adv 3 0);
    };
  ]

let ex_var_avoids_val_zero_res = [ [ nat_adv 3 1 ]; [ nat_adv 3 2 ] ]

let ex_var_avoids_val_one =
  [
    {
      name = "maino";
      args = [ ("o", nat_adt 3) ];
      body = Neqo (Var ("o", nat_adt 3), nat_adv 3 1);
    };
  ]

let ex_var_avoids_val_one_res = [ [ nat_adv 3 0 ]; [ nat_adv 3 2 ] ]

let ex_var_avoids_val_two =
  [
    {
      name = "maino";
      args = [ ("o", nat_adt 3) ];
      body = Neqo (Var ("o", nat_adt 3), nat_adv 3 2);
    };
  ]

let ex_var_avoids_val_two_res = [ [ nat_adv 3 0 ]; [ nat_adv 3 1 ] ]

(* let ex_var_has_val_zero_comp = Bitstring_sk.compile_sk_prgm ex_var_has_val_zero *)
let ex_var_has_val_zero_comp_res = [ [ Pair (true_adv, true_adv) ] ]

(* let ex_var_has_val_one_comp = Bitstring_sk.compile_sk_prgm ex_var_has_val_one *)
let ex_var_has_val_one_comp_res = [ [ Pair (false_adv, true_adv) ] ]

(* let ex_var_has_val_two_comp = Bitstring_sk.compile_sk_prgm ex_var_has_val_two *)
let ex_var_has_val_two_comp_res = [ [ Pair (false_adv, false_adv) ] ]

(* let ex_small_transitive_closure_comp = *)
(*   Bitstring_sk.compile_sk_prgm ex_small_transitive_closure *)

(* let ex_small_transitive_closure_ex = *)
(*   [ *)
(*     [ nat_adv 3 0; nat_adv 3 1 ]; *)
(*     [ nat_adv 3 1; nat_adv 3 2 ]; *)
(*     [ nat_adv 3 0; nat_adv 3 2 ]; *)
(*   ] *)

let ex_small_transitive_closure_comp_res =
  [
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Right Sole, Right Sole) ];
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Right Sole) ];
  ]

(* let ex_small_transitive_closure_loop_comp = *)
(*   Bitstring_sk.compile_sk_prgm ex_small_transitive_closure_loop *)

let ex_small_transitive_closure_loop_comp_res =
  [
    [ Pair (Left Sole, Left Sole); Pair (Left Sole, Left Sole) ];
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Left Sole, Left Sole); Pair (Right Sole, Right Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Left Sole, Left Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Right Sole, Left Sole); Pair (Right Sole, Right Sole) ];
    [ Pair (Right Sole, Right Sole); Pair (Left Sole, Left Sole) ];
    [ Pair (Right Sole, Right Sole); Pair (Right Sole, Left Sole) ];
    [ Pair (Right Sole, Right Sole); Pair (Right Sole, Right Sole) ];
  ]

let ex_neqo =
  [
    {
      name = "maino";
      args = [ ("x", bool_adt); ("y", bool_adt) ];
      body = Neqo (Var ("x", bool_adt), Var ("y", bool_adt));
    };
  ]

let ex_neqo_res = [ [ true_adv; false_adv ]; [ false_adv; true_adv ] ]

(* let ex_neqo_big = *)
(*   Bitstring_sk.compile_sk_prgm *)
(*     [ *)
(*       { *)
(*         name = "maino"; *)
(*         args = [ ("x", nat_adt 4); ("y", nat_adt 4) ]; *)
(*         body = Neqo (("x", nat_adt 4), ("y", nat_adt 4)); *)
(*       }; *)
(*     ] *)

(* let ex_neqo_big_res = *)
(*   [ *)
(*     [ nat_adv 4 0; nat_adv 4 1 ]; *)
(*     [ nat_adv 4 0; nat_adv 4 2 ]; *)
(*     [ nat_adv 4 0; nat_adv 4 3 ]; *)
(*     [ nat_adv 4 1; nat_adv 4 0 ]; *)
(*     [ nat_adv 4 1; nat_adv 4 2 ]; *)
(*     [ nat_adv 4 1; nat_adv 4 3 ]; *)
(*     [ nat_adv 4 2; nat_adv 4 0 ]; *)
(*     [ nat_adv 4 2; nat_adv 4 1 ]; *)
(*     [ nat_adv 4 2; nat_adv 4 3 ]; *)
(*     [ nat_adv 4 3; nat_adv 4 0 ]; *)
(*     [ nat_adv 4 3; nat_adv 4 1 ]; *)
(*     [ nat_adv 4 3; nat_adv 4 2 ]; *)
(*   ] *)
(*   |> List.map (List.map (fun x -> Bitstring_sk.compile_adv x (nat_adt 4))) *)

(* TODO: add coerced_unify tests *)

let ex_sudoku_4x4 =
  [
    {
      name = "valid_4x4";
      args =
        [
          ("a", nat_adt 4); ("b", nat_adt 4); ("c", nat_adt 4); ("d", nat_adt 4);
        ];
      body =
        conj
          [
            Neqo (Var ("a", nat_adt 4), Var ("b", nat_adt 4));
            Neqo (Var ("a", nat_adt 4), Var ("c", nat_adt 4));
            Neqo (Var ("a", nat_adt 4), Var ("d", nat_adt 4));
            Neqo (Var ("b", nat_adt 4), Var ("c", nat_adt 4));
            Neqo (Var ("b", nat_adt 4), Var ("d", nat_adt 4));
            Neqo (Var ("c", nat_adt 4), Var ("d", nat_adt 4));
          ];
    };
    {
      name = "sudoku_4x4";
      args =
        [
          ("a", nat_adt 4);
          ("b", nat_adt 4);
          ("c", nat_adt 4);
          ("d", nat_adt 4);
          ("e", nat_adt 4);
          ("f", nat_adt 4);
          ("g", nat_adt 4);
          ("h", nat_adt 4);
          ("i", nat_adt 4);
          ("j", nat_adt 4);
          ("k", nat_adt 4);
          ("l", nat_adt 4);
          ("m", nat_adt 4);
          ("n", nat_adt 4);
          ("o", nat_adt 4);
          ("p", nat_adt 4);
        ];
      body =
        conj
          [
            Rel
              ( "valid_4x4",
                [
                  ("a", nat_adt 4);
                  ("b", nat_adt 4);
                  ("c", nat_adt 4);
                  ("d", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("a", nat_adt 4);
                  ("b", nat_adt 4);
                  ("e", nat_adt 4);
                  ("f", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("a", nat_adt 4);
                  ("e", nat_adt 4);
                  ("i", nat_adt 4);
                  ("m", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("i", nat_adt 4);
                  ("j", nat_adt 4);
                  ("m", nat_adt 4);
                  ("n", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("i", nat_adt 4);
                  ("j", nat_adt 4);
                  ("k", nat_adt 4);
                  ("l", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("k", nat_adt 4);
                  ("l", nat_adt 4);
                  ("o", nat_adt 4);
                  ("p", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("m", nat_adt 4);
                  ("n", nat_adt 4);
                  ("o", nat_adt 4);
                  ("p", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("b", nat_adt 4);
                  ("f", nat_adt 4);
                  ("j", nat_adt 4);
                  ("n", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("e", nat_adt 4);
                  ("f", nat_adt 4);
                  ("g", nat_adt 4);
                  ("h", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("c", nat_adt 4);
                  ("d", nat_adt 4);
                  ("g", nat_adt 4);
                  ("h", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("d", nat_adt 4);
                  ("h", nat_adt 4);
                  ("l", nat_adt 4);
                  ("p", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  ("c", nat_adt 4);
                  ("g", nat_adt 4);
                  ("k", nat_adt 4);
                  ("o", nat_adt 4);
                ] );
          ];
    };
    {
      name = "maino";
      args =
        [
          ("a", nat_adt 4);
          ("b", nat_adt 4);
          ("c", nat_adt 4);
          ("d", nat_adt 4);
          ("e", nat_adt 4);
          ("f", nat_adt 4);
          ("g", nat_adt 4);
          ("h", nat_adt 4);
          ("i", nat_adt 4);
          ("j", nat_adt 4);
          ("k", nat_adt 4);
          ("l", nat_adt 4);
          ("m", nat_adt 4);
          ("n", nat_adt 4);
          ("o", nat_adt 4);
          ("p", nat_adt 4);
        ];
      body =
        conj
          [
            Eqo (Var ("a", nat_adt 4), nat_adv 4 3);
            Eqo (Var ("c", nat_adt 4), nat_adv 4 0);
            Eqo (Var ("n", nat_adt 4), nat_adv 4 0);
            Eqo (Var ("p", nat_adt 4), nat_adv 4 2);
            Rel
              ( "sudoku_4x4",
                [
                  ("a", nat_adt 4);
                  ("b", nat_adt 4);
                  ("c", nat_adt 4);
                  ("d", nat_adt 4);
                  ("e", nat_adt 4);
                  ("f", nat_adt 4);
                  ("g", nat_adt 4);
                  ("h", nat_adt 4);
                  ("i", nat_adt 4);
                  ("j", nat_adt 4);
                  ("k", nat_adt 4);
                  ("l", nat_adt 4);
                  ("m", nat_adt 4);
                  ("n", nat_adt 4);
                  ("o", nat_adt 4);
                  ("p", nat_adt 4);
                ] );
          ];
    };
  ]

let ex_sudoku_4x4_res_partial =
  [
    nat_adv 3 4;
    nat_adv 2 4;
    nat_adv 0 4;
    nat_adv 1 4;
    nat_adv 0 4;
    nat_adv 1 4;
    nat_adv 2 4;
    nat_adv 3 4;
    nat_adv 2 4;
    nat_adv 3 4;
    nat_adv 1 4;
    nat_adv 0 4;
    nat_adv 1 4;
    nat_adv 0 4;
    nat_adv 3 4;
    nat_adv 2 4;
  ]

(* run tests *)

let test_example (eskpm : 'a sk_prgm -> ('a * adv list) list) (ex_name : string)
    (prgm : 'a sk_prgm) (res : adv list list) =
  print_endline ex_name;
  let prgm_res = List.map snd (eskpm prgm) in
  assert (List.sort compare prgm_res = List.sort compare res)

let test_example_partial (eskpm : 'a sk_prgm -> ('a * adv list) list)
    (ex_name : string) (prgm : 'a sk_prgm) (res : adv list) =
  print_endline ex_name;
  let prgm_res = List.map snd (eskpm prgm) in
  assert (List.mem res prgm_res)

let test_example_weight (eskpm : 'a sk_prgm -> ('a * adv list) list)
    (ex_name : string) (prgm : 'a sk_prgm) (res : ('a * adv list) list) =
  print_endline ex_name;
  let prgm_res = eskpm prgm in
  assert (List.sort compare prgm_res = List.sort compare res)
