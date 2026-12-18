

From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Import Network.

From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms (* for Proper *).

Module Choreography := Choreography.Choreography.

From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Require Import Stdlib.Structures.Equalities.
Import Actor.Map.Tactics.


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

    Fixpoint epp (A : Actor.t) (pat : Choreography.Pattern.t) : Expr.Pattern.t :=
    match pat with
    | Choreography.Pattern.Loc B p =>
        if Actor.eq_dec A B
        then p
        else Expr.Pattern.Unit
    | Choreography.Pattern.Unit => Expr.Pattern.Unit
    | Choreography.Pattern.Pair pat1 pat2 =>
        Expr.Pattern.Pair (epp A pat1) (epp A pat2)
    end.


    Lemma WT_epp : forall G D p τ,
    Choreography.Pattern.WellTyped G D p τ ->
    forall A,
    Expr.Pattern.WellTyped (ChorEnv.find A G) (ChorEnv.find A D) (epp A p) (Typ.epp A τ).
    Proof.
    intros ? ? ? ? HWT.
    induction HWT; intros B;
        simpl.
    * Actor.Map.Proofs.compare B A; auto.
        constructor.
        { apply H. Actor.simplify. }
        { apply H0. Actor.simplify. }
    * ChorEnv.specialize_with B.
        constructor; auto.
        { rewrite H. auto with var_db. }
        { rewrite H0. auto with var_db. }
    * econstructor; eauto.
    Qed.

End Pattern.

Module Process.

    Fixpoint epp (A : Actor.t) (c : Choreography.t) : Network.Process.t :=
    match c with

    | Choreography.Loc B e =>
        if Actor.eq_dec A B
        then Process.Ret e
        else Process.Ret Expr.Unit

    | Choreography.Unit => Process.Ret Expr.Unit

    | Choreography.Pair C1 C2 => Process.Pair (epp A C1) (epp A C2)

    | Choreography.LetIn pat C1 C2 =>
        Process.LetIn (Pattern.epp A pat) (epp A C1) (epp A C2)

    | Choreography.Send B1 e B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret e
        else Process.Send e B2
        else if Actor.eq_dec A B2
        then Process.Receive B1
        else Process.Ret Expr.Unit

    | Choreography.EPR B1 B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret
            (Expr.Unitary Config.Unitary.CNOT
                (Expr.Pair (Expr.Unitary Config.Unitary.H (Expr.New (Expr.Bit false)))
                    (Expr.New (Expr.Bit false))))
        else Process.Pair (Process.EPR B2) (Process.Ret Expr.Unit)
        else if Actor.eq_dec A B2
        then Process.Pair (Process.Ret Expr.Unit) (Process.EPR B1)
        else Process.Pair (Process.Ret Expr.Unit) (Process.Ret Expr.Unit)

    | Choreography.If B e C1 C2 =>
        let tgts := Actor.FSet.remove B (Actor.FSet.union (Choreography.actors C1) (Choreography.actors C2)) in
        if Actor.eq_dec A B
        then Process.SendIf e tgts (epp A C1) (epp A C2)
        else if Actor.Map.FSetProofs.in_dec A tgts
        then Process.ReceiveIf B (epp A C1) (epp A C2)
        else (*Process.Unit*) (* depends on structure of the return type of C1/C2 *)
        epp A C1

    end.


    (* TODO: move this to ChorEnv.v *)
    Lemma ChorEnv_find_concat : forall X A (G1 G2 : ChorEnv.t X),
    Var.Map.Equal
        (ChorEnv.find A (ChorEnv.concat G1 G2))
        (Var.Map.concat (ChorEnv.find A G1) (ChorEnv.find A G2)).
    Admitted.
    #[global] Hint Rewrite ChorEnv_find_concat : var_db.

    (* TODO: move to Base *)
    Lemma setminus_union : forall {A} X1 X2 (M : Var.Map.t A),
    Var.Map.Equal
        (Var.Map.setminus (Var.FSet.union X1 X2) M)
        (Var.Map.setminus X1 (Var.Map.setminus X2 M)).
    Proof.
    intros.
    intros z. Var.simplify.
    repeat match goal with
        | [ |- context[Var.Map.FSetProofs.in_dec ?x ?X ]] =>
        destruct (Var.Map.FSetProofs.in_dec x X); auto
        end;
        Var.simplify.
    Qed.
    #[global] Hint Rewrite @setminus_union : var_db.

    Lemma domain_concat : forall X (M1 M2 : Var.Map.t X),
    Var.FSet.Equal
        (Var.Map.domain (Var.Map.concat M1 M2))
        (Var.FSet.union (Var.Map.domain M1) (Var.Map.domain M2)).
    Proof.
    intros.
    intros x. Var.simplify.
    Qed.
    #[global] Hint Rewrite domain_concat : var_db.

    Lemma find_remove_domain : forall p X G0 D0 τ A (G : ChorEnv.t X),
    Choreography.Pattern.WellTyped G0 D0 p τ ->
    Var.Map.Equal
        (ChorEnv.find A (Choreography.Pattern.remove_domain p G))
        (Var.Map.setminus (Var.FSet.union (Var.Map.domain (ChorEnv.find A G0)) (Var.Map.domain (ChorEnv.find A D0))) (ChorEnv.find A G)).
    Proof.
    induction p as [A0 p0 | | p1 p2];
        intros ? ? ? ? ? ? HWT;
        inversion HWT; subst; clear HWT.
    * simpl.
        autorewrite with var_db.
        Actor.Map.Tactics.compare A A0.
        2:{
        ChorEnv.specialize_with A.
        Actor.simplify.
        assert (Heq' : A0 <> A) by auto.
        specialize (H1 Heq').
        specialize (H4 Heq').
        Var.simplify.
        rewrite H1. rewrite H4.
        Var.simplify.
        }
        { erewrite Expr.Pattern.WT_pattern_vars; eauto.
        intros z. Var.simplify.
        }

    * simpl. ChorEnv.specialize_with A.
        rewrite H, H0.
        Var.simplify.
        
    * simpl.
        rename IHp1 into IHp2, p2 into IHp1, p3 into p2.
        erewrite IHp1; eauto.
        erewrite IHp2; eauto.
        ChorEnv.specialize_with A.
        Var.Map.Tactics.reflect_partition.
        rewrite Heq, Heq0.
        Var.simplify.
        intros z.
        Var.simplify.
        repeat match goal with
        | [ |- context[Var.Map.FSetProofs.in_dec ?x ?X ]] =>
        destruct (Var.Map.FSetProofs.in_dec x X); auto
        end;
        Var.simplify.
    Qed.

    Lemma WT_EPP : forall G D T C τ,
    Choreography.WellTyped G D T C τ ->
    forall A,
    Process.WellTyped (ChorEnv.find A G) (ChorEnv.find A D) (ChorEnv.find A T) (epp A C) (Typ.epp A τ).
    Proof.
    intros G D T C τ HWT.
    induction HWT; intros A0;
        simpl in *;
        try discriminate.
    * eapply Process.WTLetIn; eauto.
        inversion H; subst; clear H.
        econstructor; eauto.
        { apply Pattern.WT_epp; eauto. }
        rewrite H4. autorewrite with var_db.
        erewrite find_remove_domain; eauto.
        Var.simplify.
        intros z.
        Var.simplify.
        destruct (Var.Map.find z (ChorEnv.find A0 Γ0))
        eqn:HfindΓ0; auto.
        destruct (Var.Map.FSetProofs.in_dec z (Var.Map.domain (ChorEnv.find A0 Γ0))) as [Hin | Hnin]; auto.
        {
        (* contradiction *)
        exfalso.
        rewrite Var.Map.Proofs.domain_In in Hin.
        rewrite Var.Map.Properties.F.in_find_iff in Hin.
        contradiction.
        }
        
    * (* Ret *)
        Actor.Map.Tactics.compare A0 A; try discriminate.
        2:{ constructor. constructor.
        apply H0. Actor.simplify.
        apply H1. Actor.simplify.
        }
        constructor; auto.
    * repeat constructor; auto.
        { specialize (H A0). Var.solve. }
        { specialize (H0 A0). Var.solve. }
    * econstructor; eauto.
    
    * Actor.Map.Tactics.compare A0 A;
        Actor.Map.Tactics.compare A0 B.
        { (* A0 = A = B *)
        constructor; auto.
        }
        { (* A = A0 ≠ B *)
        econstructor; eauto.
        }
        { (* A ≠ A0 = B *)
        subst.
        econstructor; eauto.
        { apply H0. Actor.simplify. } 
        { apply H1. Actor.simplify. } 
        }
        { (* A ≠ A0 ≠ B *)
        repeat constructor.
        { apply H0. Actor.simplify. } 
        { apply H1. Actor.simplify. } 
        }
    * Actor.Map.Tactics.compare A0 A;
        Actor.Map.Tactics.compare A0 B; subst;
        try eapply Process.WTPair
            with (Δ2 := Var.Map.empty _) 
                (Δ1 := Var.Map.empty _)
                (Θ2 := Var.Map.empty _)
                (Θ1 := Var.Map.empty _);
        repeat match goal with
        | [ |- Process.WellTyped _ _ _ _ _ ] =>
            constructor; Var.solve
        | [ |- Expr.WellTyped _ _ _ _ _ ] =>
            constructor; Var.solve
        | [ H : ChorEnv.Empty ?M
            |- Var.Map.Partition (ChorEnv.find ?X ?M) _ _ ] =>
            rewrite (H X); auto with var_db
        end.

        (* self-EPR *)
        apply Expr.WTPair
        with (Δ1 := Var.Map.empty _)
            (Δ2 := Var.Map.empty _)
            (Θ1 := Var.Map.empty _)
            (Θ2 := Var.Map.empty _).
        3:{ specialize (H B). rewrite H.
            auto with var_db.
        }
        3:{
        specialize (H0 B). rewrite H0.
        auto with var_db.
        }
        2:{
        constructor. constructor; auto with var_db.
        }
        {
        constructor; auto.
        constructor; auto.
        constructor; auto with var_db.
        }

    * (* IF *)
        ChorEnv.specialize_partition A0.
        Actor.Map.Tactics.compare A0 A.
        { (* A0 = A *)
        econstructor; eauto;
            ChorEnv.simplify.
        }
        (* A0 <> A *)
        unfold Actor.Map.singleton in *.
        ChorEnv.simplify.
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 D).
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 T).
        destruct (Actor.Map.FSetProofs.in_dec A0 (Actor.FSet.remove A (Actor.FSet.union (Choreography.actors C1) (Choreography.actors C2))))
        as [Hin | Hin].
        { (* in *)
        econstructor; eauto.
        }
        {
        (* Lemma: If A0 ∉ actors(C) and C : τ 
            then Typ.epp A0 τ = Unit? Rather, it should be
            unit up to the structure of tau... *)
        auto.
        }
    Qed.

End Process.

Module Network.

    (* EPP_N C' N' means that
      epp A C' -eps-> N'[A] for every A. *)
    Inductive EPP_N C : Network.t -> Prop :=
    | EPP_N_empty : forall N,
    Actor.Map.Empty N ->
    EPP_N C N
    | EPP_N_add : forall A PA N,
    Actor.Map.MapsTo A PA N ->
    Process.Equiv PA (Process.epp A C) ->
    EPP_N C (Actor.Map.remove A N) ->
    EPP_N C N.


End Network.