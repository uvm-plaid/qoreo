(* Algorithmic type checking *) 

From Stdlib Require Export FSets.FMapList FSets.FSetList FSets.FMapFacts OrderedType OrderedTypeEx.
From QuantumLib Require Export Matrix Pad Quantum.
From Qoreo Require Export Expr.Expr.
Export Var.Map.Tactics.

Set Primitive Projections.

Structure ltp := { Df : Var.Map.t Typ.t; Tf : Var.Map.t nat; tf : Expr.Typ.t }.

Module Pattern.

  Fixpoint typecheck (p : Expr.Pattern.t) (tp : Typ.t)
    : option (Var.Map.t Expr.Typ.t * Var.Map.t Expr.Typ.t) :=
    match p, tp with
    | Expr.Pattern.Var x, _ => Some (Var.Map.empty Typ.t, Var.Map.singleton x tp)
    | Expr.Pattern.Bang x, Expr.Typ.BANG tp' => Some (Var.Map.singleton x tp', Var.Map.empty Typ.t)
    | Expr.Pattern.Unit, Expr.Typ.Unit => Some (Var.Map.empty Typ.t, Var.Map.empty Typ.t)
    | Expr.Pattern.Pair p1 p2, Expr.Typ.Tensor tp1 tp2 =>
        match typecheck p1 tp1 with
        | None => None
        | Some (G1,D1) =>
            match typecheck p2 tp2 with
            | None => None
            | Some (G2,D2) =>
                if Var.Map.disjoint G1 G2 && Var.Map.disjoint D1 D2 then
                  Some (Var.Map.concat G1 G2, Var.Map.concat D1 D2)
                else None
            end
        end
    | _, _ => None
    end.
  
  Definition extends G0 D0 G D : option (Var.Map.t Expr.Typ.t * Var.Map.t Expr.Typ.t) :=
    if Var.Map.disjoint D D0 && Var.Map.disjoint D G0 then
      Some (Var.Map.concat G0 (Var.Map.setminus (Var.Map.domain D0) G), Var.Map.concat D D0)
    else None.
  
  (* Check if all the linear variables in p are disjoint from the environment D *)
  Fixpoint disjoint (D : Var.Map.t Expr.Typ.t) (p : Pattern.t) : bool :=
    match p with
    | Pattern.Var x =>
        match Var.Map.find x D with
        | Some _ => false
        | None => true
        end
    | Pattern.Bang _ => true
    | Pattern.Unit => true
    | Pattern.Pair p1 p2 => disjoint D p1 && disjoint D p2
    end.

End Pattern.

(*
  Invariants:
   - Var.Map.find x (Var.Map.remove x D) = None
   - Var.Map.find q (Var.Map.remove q T) = None
  Correctness (where u+ is disjoint union):
   Expr.WellTyped G D (T u+ T') e t <=>
      Typecheck.typecheck G (D u+ D') (T u+ T') e = Some {| Df := D', Tf := T', tf := t |}
 *)
Fixpoint typecheck (G D : Var.Map.t Typ.t) (T : Var.Map.t nat) (e : Expr.t) : option ltp :=
  match e with
  | Bit _ => Some {| Df := D; Tf := T; tf := BIT |}
  | Unit  => Some {| Df := D; Tf := T; tf := Typ.Unit |}
  | QRef q =>
      match Var.Map.find q T with
      | None => None
      | Some _ => Some {| Df := D; Tf := Var.Map.remove q T; tf := QUBIT |}
      end
  | Var x =>
      match Var.Map.find x G with
      | None =>
          match Var.Map.find x D with
          | None => None
          | Some t => Some {| Df := Var.Map.remove x D; Tf := T; tf := t |}
          end
      | Some t => Some {| Df := D; Tf := T; tf := t |}
      end
  | Meas e1 =>
      match typecheck G D T e1 with
      | Some {| Df := D1; Tf := T1; tf := QUBIT |} => Some {| Df := D1; Tf := T1; tf := BANG BIT |}
      | _ => None
      end
  | New e1 =>
      match typecheck G D T e1 with
      | Some {| Df := D1; Tf := T1; tf := BIT |} => Some {| Df := D1; Tf := T1; tf := QUBIT |}
      | _ => None
      end
  | Unitary U e1 =>
      match (typecheck G D T e1, Expr.Typ.type_of_unitary U) with
      | (Some {| Df := D1; Tf:= T1; tf := QUBIT |} as sltp1, QUBIT) => sltp1  
      | (Some {| Df := D1; Tf:= T1; tf := Tensor QUBIT QUBIT|} as sltp1,
            Tensor QUBIT QUBIT) => sltp1
      | _  => None
      end
  | Bang e =>
      match typecheck G D T e with
      | None => None
      | Some ltp =>
          if Var.Map.domain_eqb ltp.(Df) D &&
             Var.Map.domain_eqb ltp.(Tf) T
          then Some {| Df := D; Tf := T; tf := BANG ltp.(tf) |}
          else None
      end

  | LetIn p e1 e2 =>
    match typecheck G D T e1 with
    | Some {| Df := D'; Tf := T'; tf := tp |} =>
      match Pattern.typecheck p tp with
        Some (G0, D0) =>         
          match Pattern.extends G0 D0 G D' with
          | Some (G'', D'') =>
              match typecheck G'' D'' T' e2 with
              | Some result =>
                  (* check that none of the linear variables in p have remained unused *)
                  if Var.Map.disjoint (Df result) D0 
                  then Some result
                  else None
              | None => None
              end
          | None => None
          end
      | _ => None
      end
    | _ => None
    end
  | If e1 e2 e3 =>
      match typecheck G D T e1 with
      | Some {| Df := D1; Tf := T1; tf := BIT |} =>
          match (typecheck G D1 T1 e2,
                  typecheck G D1 T1 e3) with
          | (None,_) | (_, None) => None
          | (Some ltp2, Some ltp3) =>
              if
                Var.Map.domain_eqb ltp2.(Df) ltp3.(Df) &&
                  Var.Map.domain_eqb ltp2.(Tf) ltp3.(Tf) &&
                  Typ.eqb ltp2.(tf) ltp3.(tf)                                              
              then Some ltp2 else None
          end
      | _ => None
      end
  | Pair e1 e2 =>
      match typecheck G D T e1 with
      | None => None
      | Some ltp1 =>
          match typecheck G ltp1.(Df) ltp1.(Tf) e2 with
          | None => None
          | Some ltp2 => Some {| Df := ltp2.(Df); Tf := ltp2.(Tf); tf := Tensor ltp1.(tf) ltp2.(tf) |}
          end
      end
  | App e1 e2 =>
      match typecheck G D T e1 with
      | Some {| Df := D1; Tf := T1; tf := Lolli t1 t2 |} =>
          match typecheck G D1 T1 e2 with
          | Some {| Df := D2; Tf := T2; tf := t1' |} => 
              if (Typ.eqb t1 t1') then Some {| Df := D2; Tf := T2; tf := t2 |}
              else None
          | None => None
          end
      | _ => None
      end
  | Lambda x t e =>
      match Var.Map.find x D with
      | None =>
          match typecheck (Var.Map.remove x G) (Var.Map.add x t D) T e with
          | None => None
          | Some ltp =>
              match Var.Map.find x ltp.(Df) with
              | Some _ => None
              | None => Some {| Df := (Df ltp); Tf := (Tf ltp); tf := Lolli t (tf ltp) |} 
              end
          end
      | _ => None
      end
  | Fix f x t1 t2 e =>
      if Var.eq_dec f x then None else
        match typecheck (Var.Map.add f (Lolli (BANG t1) t2) (Var.Map.add x t1 G)) D T e with
        | None => None
        | Some  {| Df := D'; Tf := T'; tf := t2' |} =>
            if
              Var.Map.domain_eqb D' D &&
                Var.Map.domain_eqb T' T &&
                Typ.eqb t2' t2                                              
            then Some {| Df := D; Tf := T; tf := Lolli (BANG t1) t2|} else None
        end
  end.

Variant typecheck_result : Type := success (t : Typ.t) | failure.

Definition toplevel_typecheck (T : Var.Map.t nat) (e : Expr.t) : typecheck_result :=
  match typecheck (Var.Map.empty Typ.t) (Var.Map.empty Typ.t) T e with
  | None => failure
  | Some {| Df := D; Tf := _; tf := t |} =>
      if Var.Map.domain_eqb D (Var.Map.empty Typ.t) then success t else failure
  end.
