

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

(* TODO: can move this to Choreography.v *)

Module Shape.
    (* A shape tells us the structure of a type/pattern without the corresponding local type/local pattern components. *)
    Inductive t :=
    | Loc : Actor.t -> t
    | Unit : t
    | Pair : t -> t -> t.

    Fixpoint unit (s : t) : Process.t :=
      match s with
      | Loc _
      | Unit => Network.Process.Ret Expr.Unit
      | Pair s1 s2 => Process.Pair (unit s1) (unit s2)
      end.
    
    Fixpoint unit_pat (s : t) : Expr.Pattern.t :=
      match s with
      | Loc _ | Unit => Expr.Pattern.Unit
      | Pair s1 s2 => Expr.Pattern.Pair (unit_pat s1) (unit_pat s2)
      end.

    Fixpoint of_typ (tp : Choreography.Typ.t) : t :=
        match tp with
        | Choreography.Typ.Local A _ => Loc A
        | Choreography.Typ.Unit => Unit
        | Choreography.Typ.Tensor tp1 tp2 =>
            Pair (of_typ tp1) (of_typ tp2)
        end.

    Fixpoint of_pat (p : Choreography.Pattern.t) : t :=
      match p with
      | Choreography.Pattern.Loc A _ => Loc A
      | Choreography.Pattern.Unit => Unit
      | Choreography.Pattern.Pair p1 p2 =>
        Pair (of_pat p1) (of_pat p2)
      end.


    Lemma WellTyped_unit : forall tau G D T s A,
        Var.Map.Empty D ->
        Var.Map.Empty T ->
        s = of_typ tau ->
        ~ Actor.FSet.In A (Choreography.Typ.actors tau) ->
        Process.WellTyped G D T (unit s) (Typ.epp A tau).
    Proof.
      induction tau; intros ? ? ? ? ? HD HT ? Hin;
        subst; simpl in *.
      * Actor.simplify. constructor. constructor; auto.
      * constructor. constructor; auto.
      * Actor.simplify.
        econstructor.
        + apply IHtau1; auto with var_db.
        + apply IHtau2; auto with var_db.
        + Var.simplify. auto with var_db.
        + Var.simplify. auto with var_db.
    Qed.


    Inductive WellFormedPattern : Choreography.Pattern.t -> t -> Prop :=
    | WFPLoc : forall A e,
      WellFormedPattern (Choreography.Pattern.Loc A e) (Loc A)
    | WFPUnit :
      WellFormedPattern Choreography.Pattern.Unit Unit
    | WFPPair : forall p1 p2 s1 s2,
      WellFormedPattern p1 s1 ->
      WellFormedPattern p2 s2 ->
      WellFormedPattern (Choreography.Pattern.Pair p1 p2) (Pair s1 s2).

    Inductive WellFormedChoreography : Choreography.t -> t -> Prop :=
    | WFLetIn : forall p C1 C2 s1 s2,
      WellFormedChoreography C1 s1 ->
      WellFormedPattern p s1 ->
      WellFormedChoreography C2 s2 ->
      WellFormedChoreography (Choreography.LetIn p C1 C2) s2
    | WFLoc : forall A e,
      WellFormedChoreography (Choreography.Loc A e) (Loc A)
    | WFUnit :
      WellFormedChoreography Choreography.Unit Unit
    | WFPair : forall C1 C2 s1 s2,
      WellFormedChoreography C1 s1 ->
      WellFormedChoreography C2 s2 ->
      WellFormedChoreography (Choreography.Pair C1 C2) (Pair s1 s2)
    | WFSend : forall A e B,
      WellFormedChoreography (Choreography.Send A e B) (Loc B)
    | WFEPR : forall A B,
      WellFormedChoreography (Choreography.EPR A B) (Pair (Loc A) (Loc B))
    | WFIf : forall A e C1 C2 s,
      WellFormedChoreography C1 s ->
      WellFormedChoreography C2 s ->
      WellFormedChoreography (Choreography.If A e C1 C2) s
    .


    Lemma WT_WF_Pattern : forall G D p τ,
        Choreography.Pattern.WellTyped G D p τ ->
        WellFormedPattern p (of_typ τ).
    Proof.
      intros ? ? ? ? HWT.
      induction HWT; simpl; try constructor; auto.
    Qed.


    Lemma WT_WF_Choreography : forall G D T C τ,
        Choreography.WellTyped G D T C τ ->
        WellFormedChoreography C (of_typ τ).
    Proof.
      intros ? ? ? ? ? HWT.
      induction HWT; simpl; try (constructor; auto; fail).
      * inversion H; subst; clear H.
        econstructor; eauto.
        eapply WT_WF_Pattern; eauto.
    Qed.


    Lemma of_typ_pat : forall p s,
        WellFormedPattern p s ->
        of_pat p = s.
    Proof.
        intros ? ? HWF.
        induction HWF; simpl; auto.
        rewrite IHHWF1, IHHWF2; auto.
    Qed.

  Fixpoint actors (s : t) : Actor.FSet.t :=
    match s with
    | Unit => Actor.FSet.empty
    | Loc A => Actor.FSet.singleton A
    | Pair s1 s2 => Actor.FSet.union (actors s1) (actors s2)
    end.

  Lemma in_pat_in_shape_iff : forall p s,
    WellFormedPattern p s ->
    Actor.FSet.Equal (Choreography.Pattern.actors p)
                     (actors s).
  Proof.
    intros ? ? HWF.
    induction HWF; simpl; Actor.simplify.
    rewrite IHHWF1, IHHWF2. reflexivity.
  Qed.

  Lemma in_choreography_in_shape : forall C s,
    WellFormedChoreography C s ->
    Actor.FSet.Subset (actors s)
                    (Choreography.Choreography.actors C).
  Proof.
    intros ? ? HWF.
    induction HWF; intros D; simpl; Actor.simplify.
    intros [Hin | Hin].
    * left. apply IHHWF1; auto.
    * right. apply IHHWF2; auto.
  Qed.

End Shape.

Module Process.

    
    Fixpoint epp (A : Actor.t) (c : Choreography.t) (s : Shape.t) : Network.Process.t :=
    match c with

    | Choreography.Loc B e =>
        if Actor.eq_dec A B
        then Process.Ret e
        else Process.Ret Expr.Unit

    | Choreography.Unit => Process.Ret Expr.Unit

    | Choreography.Pair C1 C2 =>
        match s with
        | Shape.Pair s1 s2 =>
            Process.Pair (epp A C1 s1) (epp A C2 s2)
        | _ => (* not well-typed *) Process.Ret Expr.Unit 
        end

    | Choreography.LetIn p C1 C2 =>
        if Actor.Map.FSetProofs.in_dec A (Choreography.actors C1)
        then Process.LetIn (Pattern.epp A p)
                           (epp A C1 (Shape.of_pat p))
                           (epp A C2 s)
        else epp A C2 s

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
        then Process.SendIf e tgts (epp A C1 s) (epp A C2 s)
        else if Actor.Map.FSetProofs.in_dec A tgts
        then Process.ReceiveIf B (epp A C1 s) (epp A C2 s)
        else (*Process.Unit*) (* depends on structure of the return type of C1/C2 *)
        Shape.unit s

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


    Lemma in_typ_in_chor : forall G D T C tau A,
    Choreography.WellTyped G D T C tau ->
    Actor.FSet.In A (Choreography.Typ.actors tau) ->
    Actor.FSet.In A (Choreography.Choreography.actors C).
    Proof.
    intros G D T C tau A HWT.
    induction HWT; simpl; intros Hin;
        Actor.simplify.
    Qed.

    Lemma in_typ_in_pat_iff : forall G D p tau A,
    Choreography.Pattern.WellTyped G D p tau ->
    Actor.FSet.In A (Choreography.Typ.actors tau)
    <->
    Actor.FSet.In A (Choreography.Pattern.actors p).
    Proof.
    intros G D p tau A HWT.
    induction HWT; simpl; Actor.simplify.
    Qed.


    Lemma partition_Empty_Empty : forall {A} (D D1 D2 : Var.Map.t A),
    Var.Map.Partition D D1 D2 ->
    Var.Map.Empty D1 /\ Var.Map.Empty D2
    <->
    Var.Map.Empty D.
    Admitted.

    Lemma well_typed_not_in_empty : forall G D T C tau A,
        Choreography.WellTyped G D T C tau ->
        ~ Actor.FSet.In A (Choreography.actors C) ->
        Var.Map.Empty (ChorEnv.find A D)
        /\
        Var.Map.Empty (ChorEnv.find A T).
    Proof.
        intros ? ? ? ? ? ? HWT.
        induction HWT; intros Hin; simpl in *;
        Actor.simplify.
        * destruct IHHWT1 as [? ?]; auto.
        destruct IHHWT2 as [? ?]; auto.
        inversion H; subst; clear H (* extends *).

        ChorEnv.specialize_with A.
        split;
            (erewrite <- partition_Empty_Empty;
                [ | eauto]);
                split; auto.

        (* WTS D2!A is empty *)
        (* Know D2'!A is empty and D2' == D2 ++ D0*)
        rename H7 into HD2'.
        erewrite <- partition_Empty_Empty in HD2'; eauto.
        destruct HD2'; auto.

        * split.
        + apply H0. Actor.simplify.
        + apply H1. Actor.simplify.
        * ChorEnv.specialize_with A.
        split; Var.solve.
        * destruct IHHWT1 as [? ?]; auto.
        destruct IHHWT2 as [? ?]; auto.

        ChorEnv.specialize_with A.
        split;
            (erewrite <- partition_Empty_Empty;
                [ | eauto]);
                split; auto.
        * split.
        + apply H0. Actor.simplify.
        + apply H1. Actor.simplify.
        * ChorEnv.specialize_with A.
        split; Var.solve.
        * destruct IHHWT1 as [? ?]; auto.
        destruct IHHWT2 as [? ?]; auto.

        ChorEnv.specialize_with A.
        split;
            (erewrite <- partition_Empty_Empty;
                [ | eauto]);
                split; auto.
        { Var.simplify. Actor.simplify. auto with var_db. }
        { Var.simplify. Actor.simplify. auto with var_db. }
    Qed.


    Lemma pat_well_typed_not_in_empty : forall G D p tau A,
        Choreography.Pattern.WellTyped G D p tau ->
        ~ Actor.FSet.In A (Choreography.Pattern.actors p) ->
        Var.Map.Empty (ChorEnv.find A G)
        /\
        Var.Map.Empty (ChorEnv.find A D).
    Proof.
        intros G D p tau A HWT.
        induction HWT; intros Hin; simpl in *;
        Actor.simplify.
        * split.
          + apply H. Actor.simplify.
          + apply H0. Actor.simplify.
        * ChorEnv.specialize_with A.
          rewrite H, H0.
          split; auto with var_db.
        * apply IHHWT1 in H1.
          apply IHHWT2 in H2.
          destruct H1; destruct H2.
          ChorEnv.specialize_with A.
          Var.Map.Tactics.reflect_partition.
          Var.Map.Tactics.rewrite_map (ChorEnv.find A G). 
          Var.Map.Tactics.rewrite_map (ChorEnv.find A D).
          Var.simplify.
          Var.Map.Tactics.rewrite_map (ChorEnv.find A G1). 
          Var.Map.Tactics.rewrite_map (ChorEnv.find A G2).
          Var.Map.Tactics.rewrite_map (ChorEnv.find A D1).
          Var.Map.Tactics.rewrite_map (ChorEnv.find A D2).
          split; Var.simplify; split; auto with var_db.
    Qed.

    Lemma WT_EPP : forall G D T C τ,
    Choreography.WellTyped G D T C τ ->
    forall s, s = Shape.of_typ τ ->
    forall A,
    Process.WellTyped (ChorEnv.find A G) (ChorEnv.find A D) (ChorEnv.find A T) (epp A C s) (Typ.epp A τ).
    Proof.
    intros G D T C τ HWT.
    induction HWT; intros s Hs A0;
        subst; simpl in *;
        try discriminate.
    * inversion H; subst; clear H. (* extends *)
      destruct (Actor.Map.FSetProofs.in_dec A0 (Choreography.actors C1))
        as [Hin0 | Hin0].
      +
        eapply Process.WTLetIn; eauto.
        {
            eapply IHHWT1; auto.
            erewrite Shape.of_typ_pat; eauto.
            eapply Shape.WT_WF_Pattern; eauto.
        }
        {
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
        }
      + ChorEnv.specialize_with A0.
        assert (Hintau : ~ Actor.FSet.In A0 (Choreography.Typ.actors tau)).
        {
          intros Hin.
          eapply in_typ_in_chor in Hin; eauto.
        }
        assert (HInp : ~ Actor.FSet.In A0 (Choreography.Pattern.actors p)).
        { erewrite <- in_typ_in_pat_iff; eauto. }

        eapply well_typed_not_in_empty in Hin0; eauto.
        destruct Hin0 as [HinD HinT].
        Var.simplify.
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 D1).
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 T1).
        Var.simplify.

        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 D).
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 T).

        assert (Hp0 : Var.Map.Empty (ChorEnv.find A0 Γ0) /\ Var.Map.Empty (ChorEnv.find A0 Δ0)).
        {
            eapply pat_well_typed_not_in_empty; eauto.
        }
        destruct Hp0 as [HΓ0 HΔ0].


        Var.simplify.
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 Δ0).
        Var.simplify.
        rewrite <- H3.
        assert (HG' : Var.Map.Equal (ChorEnv.find A0 G) (ChorEnv.find A0 G')).
        {
          rewrite H4.
          rewrite ChorEnv_find_concat.
          erewrite find_remove_domain; eauto.
          Var.simplify.
          rewrite HΓ0.
          rewrite HΔ0.
          Var.simplify.
        }
        rewrite HG'.
        
        eapply IHHWT2; auto.
      
        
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
          assert (Hin1 : ~ Actor.Map.S.In A0 (Choreography.actors C1)).
          { intros Hin0. apply Hin. Actor.simplify. }
          assert (Hin2 : ~ Actor.Map.S.In A0 (Choreography.actors C2)).
          { intros Hin0. apply Hin. Actor.simplify. }
          clear Hin.
          assert (Hctx : Var.Map.Empty (ChorEnv.find A0 D') /\ Var.Map.Empty (ChorEnv.find A0 T')).
          {
            eapply well_typed_not_in_empty; eauto.
          }
          destruct Hctx as [HD' HT'].
          
          eapply Shape.WellTyped_unit; auto.
          { 
            intros Hin.
            eapply in_typ_in_chor in Hin; eauto.
          }
        }
    Qed.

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
    Process.Equiv PA (Process.epp A C s) ->
    EPP_N s C (Actor.Map.remove A N) ->
    EPP_N s C N.


End Network.