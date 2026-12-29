

From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Import Network Shape.

Module Choreography := Choreography.Choreography.

Module Typ.
  Fixpoint epp (A : Actor.t) (τ : Choreography.Typ.t) : Expr.Typ.t :=
    match τ with
    | Choreography.Typ.Local B τ' =>
        if Actor.eq_dec A B then τ' else Expr.Typ.Unit
    | Choreography.Typ.Unit => Expr.Typ.Unit
    | Choreography.Typ.Tensor τ1 τ2 =>
        Expr.Typ.Tensor (epp A τ1) (epp A τ2)
    end.
End Typ.

Module Pattern.
  Fixpoint epp (A : Actor.t) (pat : Choreography.Pattern.t) :
    Expr.Pattern.t :=
    match pat with
    | Choreography.Pattern.Loc B p =>
        if Actor.eq_dec A B then p else Expr.Pattern.Unit
    | Choreography.Pattern.Unit => Expr.Pattern.Unit
    | Choreography.Pattern.Pair pat1 pat2 =>
        Expr.Pattern.Pair (epp A pat1) (epp A pat2)
    end.

End Pattern.

Module Process.

    Inductive EPP (A : Actor.t) : Choreography.t -> Process.t -> Prop :=
    | EPPLocEq : forall B e e',
      A = B ->
      e = e' ->
      EPP A (Choreography.Loc B e) (Process.Ret e')
    | EPPLocNeq : forall B e,
      A <> B ->
      EPP A (Choreography.Loc B e) Process.Unit
    | EPPUnit : EPP A Choreography.Unit Process.Unit
    | EPPPair : forall C1 C2 P1 P2,
      EPP A C1 P1 ->
      EPP A C2 P2 ->
      EPP A (Choreography.Pair C1 C2) (Process.Pair P1 P2)
    | EPPLetIn : forall p C1 C2 p' P1 P2,
      Actor.FSet.In A (Choreography.actors C1) ->
      p' = Pattern.epp A p ->
      EPP A C1 P1 ->
      EPP A C2 P2 ->
      EPP A (Choreography.LetIn p C1 C2) (Process.LetIn p' P1 P2)
    | EPPDelay : forall p C1 C2 P2,
      ~ Actor.FSet.In A (Choreography.actors C1) ->
      EPP A C2 P2 ->
      EPP A (Choreography.LetIn p C1 C2) P2

    | EPPSend : forall B1 e B2,
      B1 = A -> B2 <> A ->
      EPP A (Choreography.Send B1 e B2) (Process.Send e B2)
    | EPPReceive : forall B1 e B2,
      B1 <> A -> B2 = A ->
      EPP A (Choreography.Send B1 e B2) (Process.Receive B1)
    | EPPSendOther : forall B1 e B2,
      A <> B1 -> A <> B2 ->
      EPP A (Choreography.Send B1 e B2) Process.Unit
    | EPPSendSelf : forall B1 e B2,
      B1 = A -> B2 = A ->
      EPP A (Choreography.Send B1 e B2) (Process.Ret e)

    | EPPEPRL : forall B1 B2,
      B1 = A -> B2 <> A ->
      EPP A (Choreography.EPR B1 B2)
            (Process.Pair (Process.EPR B2) Process.Unit)
    | EPPEPRR : forall B1 B2,
      B1 <> A -> B2 = A ->
      EPP A (Choreography.EPR B1 B2)
            (Process.Pair Process.Unit (Process.EPR B1))
    | EPPEPROther : forall B1 B2,
      B1 <> A -> B2 <> A ->
      EPP A (Choreography.EPR B1 B2)
            (Process.Pair Process.Unit Process.Unit)

    | EPPSendIf : forall B e C1 C2 e' tgts P1 P2,
      A = B ->
      e = e' ->
      Actor.FSet.Equal tgts
        (Actor.FSet.remove B (Actor.FSet.union
                                (Choreography.actors C1)
                                (Choreography.actors C2))) ->
      EPP A C1 P1 ->
      EPP A C2 P2 ->
      EPP A (Choreography.If B e C1 C2) (Process.SendIf e' tgts P1 P2)

    | EPPReceiveIf : forall B e C1 C2 tgts P1 P2,
      A <> B ->
      Actor.FSet.Equal tgts
        (Actor.FSet.remove B (Actor.FSet.union
                                (Choreography.actors C1)
                                (Choreography.actors C2))) ->
      Actor.FSet.In A tgts ->
      EPP A C1 P1 ->
      EPP A C2 P2 ->
      EPP A (Choreography.If B e C1 C2) (Process.ReceiveIf B P1 P2)
    | EPPIfOther : forall B e C1 C2 tgts P s,
      A <> B ->
      Actor.FSet.Equal tgts
        (Actor.FSet.remove B (Actor.FSet.union
                                (Choreography.actors C1)
                                (Choreography.actors C2))) ->
      ~ Actor.FSet.In A tgts ->
      P = Shape.Process.unit s ->
      Shape.Choreography.WellFormed C1 s ->
      Shape.Choreography.WellFormed C2 s ->
      EPP A (Choreography.If B e C1 C2) P
    .

    
    Fixpoint epp (A : Actor.t) (c : Choreography.t) (s : Shape.t) : Network.Process.t :=
    match c with

    | Choreography.Loc B e =>
        if Actor.eq_dec A B
        then Process.Ret e
        else Process.Unit

    | Choreography.Unit => Process.Unit

    | Choreography.Pair C1 C2 =>
        match s with
        | Shape.Pair s1 s2 =>
            Process.Pair (epp A C1 s1) (epp A C2 s2)
        | _ => (* not well-typed *) Process.Unit
        end

    | Choreography.LetIn p C1 C2 =>
        if Actor.Map.FSetProofs.in_dec A (Choreography.actors C1)
        then Process.LetIn (Pattern.epp A p)
                           (epp A C1 (Shape.Pattern.shape p))
                           (epp A C2 s)
        else epp A C2 s

    | Choreography.Send B1 e B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret e
        else Process.Send e B2
        else if Actor.eq_dec A B2
        then Process.Receive B1
        else Process.Unit

    | Choreography.EPR B1 B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret
            (Expr.Unitary Config.Unitary.CNOT
                (Expr.Pair (Expr.Unitary Config.Unitary.H (Expr.New (Expr.Bit false)))
                    (Expr.New (Expr.Bit false))))
        else Process.Pair (Process.EPR B2) (Process.Unit)
        else if Actor.eq_dec A B2
        then Process.Pair (Process.Unit) (Process.EPR B1)
        else Process.Pair (Process.Unit) (Process.Unit)

    | Choreography.If B e C1 C2 =>
        let tgts := Actor.FSet.remove B (Actor.FSet.union (Choreography.actors C1) (Choreography.actors C2)) in
        if Actor.eq_dec A B
        then Process.SendIf e tgts (epp A C1 s) (epp A C2 s)
        else if Actor.Map.FSetProofs.in_dec A tgts
        then Process.ReceiveIf B (epp A C1 s) (epp A C2 s)
        else (*Process.Unit*) (* depends on structure of the return type of C1/C2 *)
        Shape.Process.unit s

    end.

    (* while epp supports some skipped steps, epp0 does not; it is the thing the epp steps to. *)
    Fixpoint epp0 (A : Actor.t) (C : Choreography.t) (s : Shape.t) : Network.Process.t :=
    match C with

    | Choreography.Loc B e =>
        if Actor.eq_dec A B
        then Process.Ret e
        else Process.Unit

    | Choreography.Unit => Process.Unit

    | Choreography.Pair C1 C2 =>
        match s with
        | Shape.Pair s1 s2 =>
            Process.Pair (epp0 A C1 s1) (epp0 A C2 s2)
        | _ => (* not well-typed *) Process.Unit
        end

    | Choreography.LetIn p C1 C2 =>
        Process.LetIn (Pattern.epp A p)
                           (epp0 A C1 (Shape.Pattern.shape p))
                           (epp0 A C2 s)

    | Choreography.Send B1 e B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret e
        else Process.Send e B2
        else if Actor.eq_dec A B2
        then Process.Receive B1
        else Process.Unit

    | Choreography.EPR B1 B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret
            (Expr.Unitary Config.Unitary.CNOT
                (Expr.Pair (Expr.Unitary Config.Unitary.H (Expr.New (Expr.Bit false)))
                    (Expr.New (Expr.Bit false))))
        else Process.Pair (Process.EPR B2) (Process.Unit)
        else if Actor.eq_dec A B2
        then Process.Pair (Process.Unit) (Process.EPR B1)
        else Process.Pair (Process.Unit) (Process.Unit)

    | Choreography.If B e C1 C2 =>
        let tgts := Actor.FSet.remove B (Actor.FSet.union (Choreography.actors C1) (Choreography.actors C2)) in
        if Actor.eq_dec A B
        then Process.SendIf e tgts (epp0 A C1 s) (epp0 A C2 s)
        else if Actor.Map.FSetProofs.in_dec A tgts
        then Process.ReceiveIf B (epp0 A C1 s) (epp0 A C2 s)
        else (*Process.Unit*) (* depends on structure of the return type of C1/C2 *)
        Shape.Process.unit s

    end.

End Process.

Module Network.

    (* EPP_N C' N' means that
      epp A C' -eps-> N'[A] for every A. *)
    Inductive EPP_N (s : Shape.t) C : Network.t -> Prop :=
    | EPP_N_empty : forall N,
    Actor.Map.Empty N ->
    EPP_N s C N
    | EPP_N_add : forall A PA N,
    Actor.Map.MapsTo A PA N ->
    PA = (Process.epp A C s) ->
    EPP_N s C (Actor.Map.remove A N) ->
    EPP_N s C N.


End Network.

From Qoreo Require Base.Config.
Module Label.
    (* Only used for proofs *)
    Import Base.Config.
    

    (* Assume T and T' will differ only via the new references *)
    Definition find_epr_refs (A B : Actor.t) T ρ (T' : ChorEnv.t nat) (ρ' : Config.t) :=
        match ChorEnv.epr A B T ρ with
        | (q1,q2,_,_) => (q1,q2)
        end.

    Inductive EPP A T ρ T' ρ' : Choreography.Label.t -> Process.Label.t -> Prop :=
    | EPPEpsilon :
      EPP A T ρ T' ρ' Choreography.Label.Epsilon Process.Label.Epsilon
    | EPPLoc : forall Θ Θ',
      Var.Map.Equal (ChorEnv.find A T) Θ ->
      ChorEnv.Equal T' (Actor.Map.add A Θ' T) ->
      EPP A T ρ T' ρ' 
        (Choreography.Label.Loc A)
        (Process.Label.Internal Θ ρ Θ' ρ')
    | EPPSend : forall e B,
      A <> B ->
      ρ = ρ' ->
      ChorEnv.Equal T T' ->
      EPP A T ρ T' ρ'
        (Choreography.Label.Send A e B)
        (Process.Label.Send e B)
    | EPPReceive : forall e B,
      A <> B ->
      EPP A T ρ T' ρ'
        (Choreography.Label.Send B e A)
        (Process.Label.Receive B e)
    | EPPEPRL : forall B q1 q2,
      A <> B ->
      find_epr_refs A B T ρ T' ρ' = (q1, q2) ->
      EPP A T ρ T' ρ'
        (Choreography.Label.EPR A B)
        (Process.Label.EPR B q1)
    | EPPEPRR : forall B q1 q2,
      A <> B ->
      find_epr_refs A B T ρ T' ρ' = (q1, q2) ->
      EPP A T ρ T' ρ'
        (Choreography.Label.EPR B A)
        (Process.Label.EPR B q2)
    | EPPSendIf : forall b tgts,
      EPP A T ρ T' ρ'
        (Choreography.Label.If A b tgts)
        (Process.Label.SendIf b tgts)
    | EPPReceiveIf : forall B b tgts,
      A <> B ->
      Actor.FSet.In A tgts ->
      EPP A T ρ T' ρ'
        (Choreography.Label.If A b tgts)
        (Process.Label.ReceiveIf b B)
    .

    
    Definition epp A T ρ T' ρ' (l : Choreography.Label.t) : Process.Label.t :=
      (* find q1 and q2 as the difference between T and T' *)
      match l with
        | Choreography.Label.Loc B =>
            if Actor.eq_dec A B
            then Process.Label.Internal (ChorEnv.find A T) ρ (ChorEnv.find A T') ρ'
            else Process.Label.Epsilon

        | Choreography.Label.Send B1 e B2 =>
            if Actor.eq_dec A B1 
            then if Actor.eq_dec A B2
            then (* A = B1 = B2 *) Process.Label.Epsilon
            else (* A = B1 ≠ B2 *)
            (Process.Label.Send e B2)
            else if Actor.eq_dec A B2
            then (* A = B2 ≠ B1 *)
            (Process.Label.Receive B1 e)
            else (* A ≠ B1, A ≠ B2 *)
            Process.Label.Epsilon

        | Choreography.Label.EPR B1 B2 =>
            let (q1,q2) := find_epr_refs B1 B2 T ρ T' ρ' in
            if Actor.eq_dec A B1
            then if Actor.eq_dec A B2
            then (* self-epr -- does not happen *)
              Process.Label.Epsilon
            else (* A = B1 *) (Process.Label.EPR B2 q1)
            else if Actor.eq_dec A B2
            then (Process.Label.EPR B1 q2)
            else Process.Label.Epsilon

        | Choreography.Label.Epsilon => Process.Label.Epsilon
        
        | Choreography.Label.If B b tgts =>
            if Actor.eq_dec A B
            then (Process.Label.SendIf b tgts)
            else if Actor.Map.FSetProofs.in_dec A tgts
            then (Process.Label.ReceiveIf b B)
            else Process.Label.Epsilon

        end.

End Label.