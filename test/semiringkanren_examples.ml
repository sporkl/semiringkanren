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
      body = Rel ("trueo", [ Var ("x", bool_adt) ]);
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
            Rel ("trueo", [ Var ("x", bool_adt) ]);
            Rel ("falseo", [ Var ("x", bool_adt) ]);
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
            Rel ("trueo", [ Var ("x", bool_adt) ]);
            Rel ("falseo", [ Var ("x", bool_adt) ]);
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
              Rel ("falseo", [ Var ("x", bool_adt) ]);
              Rel ("trueo", [ Var ("y", bool_adt) ]);
            ];
          conj
            [
              Rel ("trueo", [ Var ("x", bool_adt) ]);
              Rel ("falseo", [ Var ("y", bool_adt) ]);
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
              Rel ("trueo", [ Var ("x", bool_adt) ]);
              Rel ("trueo", [ Var ("y", bool_adt) ]);
            ];
          conj
            [
              Rel ("falseo", [ Var ("x", bool_adt) ]);
              Rel ("falseo", [ Var ("y", bool_adt) ]);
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
      body = Rel ("noto", [ false_adv; Var ("o", bool_adt) ]);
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
      body = Rel ("noto", [ false_adv; Var ("o", bool_adt) ])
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
              Rel ("noto", [ Var ("x", bool_adt); Var ("y", bool_adt) ]);
              Rel ("trueo", [ Var ("o", bool_adt) ]);
            ];
          conj
            [
              Rel ("sameo", [ Var ("x", bool_adt); Var ("y", bool_adt) ]);
              Rel ("falseo", [ Var ("o", bool_adt) ]);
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
      body = Rel ( "xoro", [ true_adv; false_adv; Var ("o", bool_adt) ] );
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
      body = Rel ( "xoro", [ Var ("o", bool_adt); true_adv; false_adv] );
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
                    Rel ("noto", [ Var ("x", bool_adt); Var ("y", bool_adt) ]);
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
      body = Rel ("sameo", [ Var ("x", bool_adt); Var ("y", bool_adt) ]);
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
              ( Rel ("maino", [ Var ("temp", bool_adt) ]),
                Rel ("noto", [ Var ("temp", bool_adt); Var ("o", bool_adt) ]) ) );
    };
  ]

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
          ( Rel ("grapho", [ Var ("x", nat_adt 3); Var ("y", nat_adt 3) ]),
            Fresh
              ( ("intermed", nat_adt 3),
                Conj
                  ( Rel
                      ("connecto", [ Var ("x", nat_adt 3); Var ("intermed", nat_adt 3) ]),
                    Rel
                      ("connecto", [ Var ("intermed", nat_adt 3); Var ("y", nat_adt 3) ])
                  ) ) );
    };
    {
      name = "maino";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body = Rel ("connecto", [ Var ("x", nat_adt 3); Var ("y", nat_adt 3) ]);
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
          ( Rel ("grapho", [ Var ("x", nat_adt 3); Var ("y", nat_adt 3) ]),
            Fresh
              ( ("intermed", nat_adt 3),
                Conj
                  ( Rel
                      ("connecto", [ Var ("x", nat_adt 3); Var ("intermed", nat_adt 3) ]),
                    Rel
                      ("connecto", [ Var ("intermed", nat_adt 3); Var ("y", nat_adt 3) ])
                  ) ) );
    };
    {
      name = "maino";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body = Rel ("connecto", [ Var ("x", nat_adt 3); Var ("y", nat_adt 3) ]);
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
          ( Rel ("grapho", [ Var ("x", nat_adt 3); Var ("y", nat_adt 3) ]),
            Fresh
              ( ("intermed", nat_adt 3),
                Conj
                  ( Rel
                      ("connecto", [ Var ("x", nat_adt 3); Var ("intermed", nat_adt 3) ]),
                    Rel
                      ("connecto", [ Var ("intermed", nat_adt 3); Var ("y", nat_adt 3) ])
                  ) ) );
    };
    {
      name = "maino";
      args = [ ("x", nat_adt 3); ("y", nat_adt 3) ];
      body =
        (* test if 2 is connected to 0, should fail *)
        Rel ("connecto", [ nat_adv 3 2; nat_adv 3 0 ]);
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

let ex_small_transitive_closure_comp =
  Bitstring_sk.compile_sk_prgm ex_small_transitive_closure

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

let ex_small_transitive_closure_loop_comp =
  Bitstring_sk.compile_sk_prgm ex_small_transitive_closure_loop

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

let ex_neqo_big =
  Bitstring_sk.compile_sk_prgm
    [
      {
        name = "maino";
        args = [ ("x", nat_adt 4); ("y", nat_adt 4) ];
        body = Neqo (Var ("x", nat_adt 4), Var ("y", nat_adt 4));
      };
    ]

let ex_neqo_big_res =
  [
    [ nat_adv 4 0; nat_adv 4 1 ];
    [ nat_adv 4 0; nat_adv 4 2 ];
    [ nat_adv 4 0; nat_adv 4 3 ];
    [ nat_adv 4 1; nat_adv 4 0 ];
    [ nat_adv 4 1; nat_adv 4 2 ];
    [ nat_adv 4 1; nat_adv 4 3 ];
    [ nat_adv 4 2; nat_adv 4 0 ];
    [ nat_adv 4 2; nat_adv 4 1 ];
    [ nat_adv 4 2; nat_adv 4 3 ];
    [ nat_adv 4 3; nat_adv 4 0 ];
    [ nat_adv 4 3; nat_adv 4 1 ];
    [ nat_adv 4 3; nat_adv 4 2 ];
  ]
  |> List.map (List.map (fun x -> Bitstring_sk.compile_nonvar_adv x (nat_adt 4)))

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
                  Var ("a", nat_adt 4);
                  Var ("b", nat_adt 4);
                  Var ("c", nat_adt 4);
                  Var ("d", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("a", nat_adt 4);
                  Var ("b", nat_adt 4);
                  Var ("e", nat_adt 4);
                  Var ("f", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("a", nat_adt 4);
                  Var ("e", nat_adt 4);
                  Var ("i", nat_adt 4);
                  Var ("m", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("i", nat_adt 4);
                  Var ("j", nat_adt 4);
                  Var ("m", nat_adt 4);
                  Var ("n", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("i", nat_adt 4);
                  Var ("j", nat_adt 4);
                  Var ("k", nat_adt 4);
                  Var ("l", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("k", nat_adt 4);
                  Var ("l", nat_adt 4);
                  Var ("o", nat_adt 4);
                  Var ("p", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("m", nat_adt 4);
                  Var ("n", nat_adt 4);
                  Var ("o", nat_adt 4);
                  Var ("p", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("b", nat_adt 4);
                  Var ("f", nat_adt 4);
                  Var ("j", nat_adt 4);
                  Var ("n", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("e", nat_adt 4);
                  Var ("f", nat_adt 4);
                  Var ("g", nat_adt 4);
                  Var ("h", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("c", nat_adt 4);
                  Var ("d", nat_adt 4);
                  Var ("g", nat_adt 4);
                  Var ("h", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("d", nat_adt 4);
                  Var ("h", nat_adt 4);
                  Var ("l", nat_adt 4);
                  Var ("p", nat_adt 4);
                ] );
            Rel
              ( "valid_4x4",
                [
                  Var ("c", nat_adt 4);
                  Var ("g", nat_adt 4);
                  Var ("k", nat_adt 4);
                  Var ("o", nat_adt 4);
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
                  Var ("a", nat_adt 4);
                  Var ("b", nat_adt 4);
                  Var ("c", nat_adt 4);
                  Var ("d", nat_adt 4);
                  Var ("e", nat_adt 4);
                  Var ("f", nat_adt 4);
                  Var ("g", nat_adt 4);
                  Var ("h", nat_adt 4);
                  Var ("i", nat_adt 4);
                  Var ("j", nat_adt 4);
                  Var ("k", nat_adt 4);
                  Var ("l", nat_adt 4);
                  Var ("m", nat_adt 4);
                  Var ("n", nat_adt 4);
                  Var ("o", nat_adt 4);
                  Var ("p", nat_adt 4);
                ] );
          ];
    };
  ]

let ex_sudoku_4x4_res_partial =
  [
    nat_adv 4 3;
    nat_adv 4 2;
    nat_adv 4 0;
    nat_adv 4 1;
    nat_adv 4 0;
    nat_adv 4 1;
    nat_adv 4 2;
    nat_adv 4 3;
    nat_adv 4 2;
    nat_adv 4 3;
    nat_adv 4 1;
    nat_adv 4 0;
    nat_adv 4 1;
    nat_adv 4 0;
    nat_adv 4 3;
    nat_adv 4 2;
  ]

let poly_sameo = {
  name = "poly_sameo";
  args = [ ("x", TVar "a"); ("y", TVar "a") ];
  body = Eqo (Var ("x", TVar "a"), Var ("y", TVar "a"))
}

let ex_poly_sameo_bool = [
  poly_sameo;
  {
    name = "maino";
    args = [("x", bool_adt); ("y", bool_adt)];
    body = Rel ("poly_sameo", [Var ("x", bool_adt); Var ("y", bool_adt)])
  } ]

let ex_poly_sameo_bool_res = [ [true_adv; true_adv]; [false_adv; false_adv] ]

let ex_poly_sameo_nat = [
  poly_sameo;
  {
    name = "maino";
    args = [("x", nat_adt 4); ("y", nat_adt 4)];
    body = Rel ("poly_sameo", [Var ("x", nat_adt 4); Var ("y", nat_adt 4)])
  } ]

let ex_poly_sameo_nat_res = [
  [nat_adv 4 0; nat_adv 4 0];
  [nat_adv 4 1; nat_adv 4 1];
  [nat_adv 4 2; nat_adv 4 2];
  [nat_adv 4 3; nat_adv 4 3]
]

let ex_poly_sameo_unit = [
  poly_sameo;
  {
    name = "maino";
    args = [("x", Unit); ("y", Unit)];
    body = Rel ("poly_sameo", [Var ("x", Unit); Var ("y", Unit)])
  }
]

let ex_poly_sameo_unit_res = [[Sole]]

let poly_diffo = {
  name = "poly_diffo";
  args = [("x", TVar "xt"); ("y", TVar "xt")];
  body = Neqo (Var ("x", TVar "xt"), Var ("y", TVar "yt"))
}

let ex_poly_diffo_nat = [
  poly_diffo;
  {
    name = "maino";
    args = [("x", nat_adt 3); ("y", nat_adt 3)];
    body = Rel("poly_diffo", [Var ("x", nat_adt 3); Var ("y", nat_adt 3)])
  }
]

let ex_poly_diffo_nat_res = [
  [nat_adv 3 0; nat_adv 3 1];
  [nat_adv 3 0; nat_adv 3 2];
  [nat_adv 3 1; nat_adv 3 0];
  [nat_adv 3 1; nat_adv 3 2];
  [nat_adv 3 2; nat_adv 3 0];
  [nat_adv 3 2; nat_adv 3 1]
]

let ex_poly_diffo_unit = [
  poly_diffo;
  {
    name = "maino";
    args = [("x", Unit); ("y", Unit)];
    body = Rel("poly_diffo", [Var ("x", Unit); Var ("y", Unit)])
  }
]

let ex_poly_diffo_unit_res = []

let poly_swap = {
  name = "poly_swap";
  args = [("x", Prod (TVar "a", TVar "b")); ("y", Prod (TVar "b", TVar "a"))];
  body =
    Fresh (("val_a", TVar "a"),
      Fresh (("val_b", TVar "b"),
        Conj (
          Eqo (
            Pair (Var ("val_a", TVar "a"), Var ("val_b", TVar "b")),
            Var ("x", Prod (TVar "a", TVar "b"))),
          Eqo (
            Pair (Var ("val_b", TVar "b"), Var ("val_a", TVar "a")),
            Var ("y", Prod (TVar "b", TVar "a"))))))
}

let ex_poly_swap = [
  poly_swap;
  {
    name = "maino";
    args = [("o", Prod (nat_adt 3, bool_adt))];
    body = 
      Rel ("poly_swap", [Pair (false_adv, nat_adv 3 2); Var ("o", Prod (nat_adt 3, bool_adt))])
  }
]

let ex_poly_swap_res = [[Pair (nat_adv 3 2, false_adv)]]

let ex_poly_swap_double = [
  poly_swap;
  {
    name = "maino";
    args = [("o", Prod (bool_adt, nat_adt 3))];
    body = 
      Fresh (("intermed", Prod (nat_adt 3, bool_adt)),
        Conj (
          Rel (
            "poly_swap",
            [Pair (false_adv, nat_adv 3 2); Var ("intermed", Prod (nat_adt 3, bool_adt))]),
          Rel (
            "poly_swap",
            [Var ("intermed", Prod (nat_adt 3, bool_adt)); Var ("o", Prod (bool_adt, nat_adt 3))])))
  }]

let ex_poly_swap_double_res = [[Pair (false_adv, nat_adv 3 2)]]

(* not exactly xor-compatible, because can have (true, false) -> (false) *)
(* but solutions should be strictly a superset of xor for bools *)
let poly_xoro = {
  name = "poly_xoro";
  args = [("x", TVar "a"); ("y", TVar "a"); ("o", TVar "a")];
  body = Disj (
    Conj (
      Eqo (Var ("x", TVar "a"), Var ("y", TVar "a")),
      Conj (
        Neqo (Var ("x", TVar "a"), Var ("o", TVar "a")),
        Neqo (Var ("y", TVar "a"), Var ("o", TVar "a")))),
    Conj (
      Neqo (Var ("x", TVar "a"), Var ("y", TVar "a")),
      Disj (
        Eqo (Var ("x", TVar "a"), Var ("o", TVar "a")),
        Eqo (Var ("y", TVar "a"), Var ("o", TVar "a")))))
}

let ex_poly_xoro = [
  xoro;
  poly_xoro;
  {
    name = "maino";
    args = [("a", bool_adt); ("b", bool_adt); ("c", bool_adt)];
    body =
      Conj (
        Rel ("xoro", [Var ("a", bool_adt); Var ("b", bool_adt); Var ("c", bool_adt)]),
        Rel ("poly_xoro", [Var ("a", bool_adt); Var ("b", bool_adt); Var ("c", bool_adt)]))}]

let ex_poly_xoro_res = [
  [false_adv; false_adv; false_adv];
  [false_adv; true_adv; true_adv];
  [true_adv; false_adv; true_adv];
  [true_adv; true_adv; false_adv]
]

let poly_rotate_left = {
  name = "poly_rotate_left";
  args =
    [("x", Prod (TVar "ta", Prod (TVar "tb", TVar "tc")));
    ("o", Prod (TVar "tb", Prod (TVar "tc", TVar "ta")))];
  body =
    Fresh (("a", TVar "ta"),
      Fresh (("b", TVar "tb"),
        Fresh (("c", TVar "tc"),
          Conj (
            Eqo (
              Pair (Var ("a", TVar "ta"), Pair (Var ("b", TVar "tb"), Var ("c", TVar "tc"))),
              Var ("x", Prod (TVar "ta", Prod (TVar "tb", TVar "tc")))),
            Eqo (
              Pair (Var ("b", TVar "tb"), Pair (Var ("c", TVar "tc"), Var ("a", TVar "ta"))),
              Var ("o", Prod (TVar "tb", Prod (TVar "tc", TVar "ta")))))))) }

let ex_poly_rotate_left = [
  poly_rotate_left;
  {
    name = "maino";
    args = [("o", Prod (nat_adt 4, Prod (nat_adt 5, nat_adt 3)))];
    body =
      Rel ("poly_rotate_left", [
        Pair (nat_adv 3 0, Pair (nat_adv 4 1, nat_adv 5 2));
        Var ("o", Prod (nat_adt 4, Prod (nat_adt 5, nat_adt 3)))]) }
]

let ex_poly_rotate_left_res = [
  [Pair (nat_adv 4 1, Pair (nat_adv 5 2, nat_adv 3 0))]
]

let ex_poly_fresh_sum_bool = [
  {
    name = "poly_fresh_sum";
    args = [("x", TVar "tx")];
    body = Fresh (("y", TVar "tx"), Succeed)
  };
  {
    name = "maino";
    args = [];
    body = Fresh (("x", bool_adt), Rel ("poly_fresh_sum", [Var ("x", bool_adt)]))
  }
]

let ex_poly_fresh_sum_bool_res_max_add = [(0.0, [])]

(* ideally should behave as if new version of rel with correct types was executed *)
let ex_poly_fresh_sum_bool_res_add_mul = [(4.0, [])]

let ex_poly_fresh_sum2_bool = [
  {
    name = "poly_fresh_sum";
    args = [("x", TVar "tx")];
    body = Fresh (("y", TVar "tx"), Eqo (Var ("x", TVar "tx"), Var ("x", TVar "tx")))
  };
  {
    name = "maino";
    args = [];
    body = Fresh (("x", bool_adt), Rel ("poly_fresh_sum", [Var ("x", bool_adt)]))
  }
]

(* same test results as prior case, but internal tvar size is probably different *)

let ex_option_is_none = [
  {
    name = "option_is_none";
    args = [("opt", Sum (Unit, TVar "a")); ("o", bool_adt)];
    body =
      Disj (
        Fresh (("x", TVar "a"),
          Conj (
            Eqo (Var ("opt", Sum (Unit, TVar "a")), Right (Var ("x", TVar "a"))),
            Eqo (Var ("o", bool_adt), false_adv))),
        Conj (
          Eqo (Var ("opt", Sum (Unit, TVar "a")), Left Sole),
          Eqo (Var ("o", bool_adt), true_adv)))
  };
  {
    name = "maino";
    args = [("o", bool_adt)];
    body =
        Rel ("option_is_none", [Right (nat_adv 5 2); Var ("o", bool_adt)])
  }
]

let ex_option_is_none_res = [[false_adv]]

let ex_rotationally_equivalent = [
  poly_rotate_left;
  {
    name = "rotationally_equivalent";
    args = [
      ("target", Prod (TVar "a", Prod (TVar "a", TVar "a")));
      ("x", Prod (TVar "a", Prod (TVar "a", TVar "a")))
    ];
    body =
      Disj (
        Eqo (
          Var ("target", Prod (TVar "a", Prod (TVar "a", TVar "a"))),
          Var ("x", Prod (TVar "a", Prod (TVar "a", TVar "a")))),
        Fresh (("rot_x", Prod (TVar "a", Prod (TVar "a", TVar "a"))),
          Conj (
            Rel ("poly_rotate_left", [
              Var ("x", Prod (TVar "a", Prod (TVar "a", TVar "a")));
              Var ("rot_x", Prod (TVar "a", Prod (TVar "a", TVar "a")))]),
            Rel ("rotate_and_check", [
              Var ("target", Prod (TVar "a", Prod (TVar "a", TVar "a")));
              Var ("rot_x", Prod (TVar "a", Prod (TVar "a", TVar "a")))]))))
  };
  {
    name = "maino";
    args = [("o", Prod (nat_adt 3, Prod (nat_adt 3, nat_adt 3)))];
    body =
      Rel ("rotationally_equivalent", [
        Pair (nat_adv 3 0, Pair (nat_adv 3 1, nat_adv 3 2));
        Var ("o", Prod (nat_adt 3, Prod (nat_adt 3, nat_adt 3)))])
  }]

let ex_rotationally_equivalent_res = [
  [Pair (nat_adv 3 0, Pair (nat_adv 3 1, nat_adv 3 2))];
  [Pair (nat_adv 3 1, Pair (nat_adv 3 2, nat_adv 3 0))];
  [Pair (nat_adv 3 2, Pair (nat_adv 3 0, nat_adv 3 1))]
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
