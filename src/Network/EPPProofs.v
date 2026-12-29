From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Import Network Shape EPP Proofs.
From Qoreo.Network Require ProcessProofs.

From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Import Actor.Map.Tactics.

Module Choreography := EPP.Choreography.

Module Pattern.

  Lemma WT_epp : forall G D p τ,
    Choreography.Pattern.WellTyped G D p τ ->
    forall A,
      Expr.Pattern.WellTyped
        (ChorEnv.find A G) (ChorEnv.find A D) (EPP.Pattern.epp A p)
        (EPP.Typ.epp A τ).
  Proof.
    intros ? ? ? ? HWT.
    induction HWT; intros B; simpl.
    * Actor.Map.Proofs.compare B A; auto.
      constructor.
      + apply H. Actor.simplify.
      + apply H0. Actor.simplify.
    * ChorEnv.specialize_with B.
      constructor; auto.
      + rewrite H. auto with var_db.
      + rewrite H0. auto with var_db.
    * econstructor; eauto.
  Qed.


End Pattern.

Module Process.

    Lemma well_typed_unit : forall tau G D T s A,
      Var.Map.Empty D ->
      Var.Map.Empty T ->
      s = Shape.Typ.shape tau ->
      ~ Actor.FSet.In A (Choreography.Typ.actors tau) ->
      Network.Process.WellTyped G D T (Shape.Process.unit s)
        (EPP.Typ.epp A tau).
    Proof.
      induction tau; intros ? ? ? ? ? HD HT ? Hin;
        subst; simpl in *.
      * Actor.simplify. constructor; auto.
      * constructor; auto.
      * Actor.simplify.
        econstructor.
        + apply IHtau1; auto with var_db.
        + apply IHtau2; auto with var_db.
        + Var.simplify. auto with var_db.
        + Var.simplify. auto with var_db.
    Qed.


    Lemma project_nonparticipant_pattern_to_unit : forall p s A,
      Shape.Pattern.WellFormed p s ->
      ~ Actor.FSet.In A (Choreography.Pattern.actors p) ->
      EPP.Pattern.epp A p = Shape.Pattern.unit s.
    Proof.
      intros ? ? ? HWF.
      induction HWF; intros Hin; simpl in *; auto.
      * Actor.simplify.
      * Actor.simplify.
        rewrite IHHWF1, IHHWF2; auto.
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
            (erewrite <- Var.Map.Proofs.partition_empty_components_iff;
                [ | eauto]);
                split; auto.

        (* WTS D2!A is empty *)
        (* Know D2'!A is empty and D2' == D2 ++ D0*)
        rename H7 into HD2'.
        erewrite <- Var.Map.Proofs.partition_empty_components_iff in HD2'; eauto.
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
            (erewrite <- Var.Map.Proofs.partition_empty_components_iff;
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
            (erewrite <- Var.Map.Proofs.partition_empty_components_iff;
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
    forall s, s = Shape.Typ.shape τ ->
    forall A,
    Process.WellTyped (ChorEnv.find A G) (ChorEnv.find A D) (ChorEnv.find A T) (EPP.Process.epp A C s) (EPP.Typ.epp A τ).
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
            erewrite Shape.Pattern.wf_eq; eauto.
            eapply Shape.Pattern.well_typed_well_formed; eauto.
        }
        {
            econstructor; eauto.
            { apply Pattern.WT_epp; eauto. }
            rewrite H4. autorewrite with var_db.
            erewrite Choreography.Pattern.find_remove_domain; eauto.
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
          rewrite ChorEnv.find_concat_env.
          erewrite Choreography.Pattern.find_remove_domain; eauto.
          Var.simplify.
          rewrite HΓ0.
          rewrite HΔ0.
          Var.simplify.
        }
        rewrite HG'.

        eapply IHHWT2; auto.

    * (* Ret *)
        Actor.Map.Tactics.compare A0 A; try discriminate.
        2:{ constructor; auto.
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
        (*{ (* A0 = A = B *)
        constructor; auto.
        }*)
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

          eapply well_typed_unit; auto.
          {
            intros Hin.
            eapply in_typ_in_chor in Hin; eauto.
          }
        }
    Qed.
    
    Lemma EPP_epp : forall A C P s,
      EPP.Process.EPP A C P ->
      Shape.Choreography.WellFormed C s ->
      Process.Equal (EPP.Process.epp A C s) P.
    Proof.
      intros A C P s HC.
      revert s.
      induction HC; intros s0 HWF; simpl; subst;
        inversion HWF; subst; clear HWF;
        try (Actor.simplify; fail).
      * f_equiv.
        { apply IHHC1; auto. }
        { apply IHHC2; auto. }
      * Actor.Map.Tactics.compare_in_next; try contradiction.
        f_equiv.
        { apply IHHC1; auto.
          erewrite Pattern.wf_eq; eauto.
        }
        { apply IHHC2; auto. }
      * Actor.Map.Tactics.compare_in_next; try contradiction.
        { apply IHHC; auto. }
      * Actor.simplify.
        f_equiv; auto.
        { symmetry; auto. }
        { apply IHHC1; auto. }
        { apply IHHC2; auto. }
      * Actor.simplify.
        rewrite H0 in *.
        Actor.Map.Tactics.compare_in_next;
          try contradiction.
        f_equiv; auto.
        { apply IHHC1; auto. }
        { apply IHHC2; auto. }
      * Actor.simplify.
        rewrite H0 in *.
        Actor.Map.Tactics.compare_in_next;
          try contradiction.
        rewrite (Shape.Choreography.wf_injective C1 s0 s); auto.
        reflexivity.
    Qed.


Hint Constructors EPP.Process.EPP : epp_db.

    Lemma EPP_Proper : forall A C P1,
      EPP.Process.EPP A C P1 ->
      forall P2, Process.Equal P1 P2 ->
      EPP.Process.EPP A C P2.
    Proof.
      intros ? ? ? HP1.
      induction HP1; intros ? HP2; subst;
        ProcessProofs.inversion_eq; auto with epp_db.
      * econstructor; eauto.
        rewrite H0. auto.
      * econstructor; eauto.
      * econstructor; eauto.
    Qed. 

    #[global] Instance EPPProper :
      Proper (eq ==> eq ==> Process.Equal ==> iff)
        EPP.Process.EPP.
    Proof.
      intros ? ? ? ? ? ? ? ? ?; subst.
      split; intros; eapply EPP_Proper; eauto.
      symmetry; auto.
    Qed.

    Lemma epp_EPP : forall C A P s,
      Shape.Choreography.WellFormed C s ->
      Process.Equal (EPP.Process.epp A C s) P ->
      EPP.Process.EPP A C P.
    Proof.
      induction C; intros ? ? ? HWF HP; simpl in *;
        inversion HWF; subst; clear HWF;
        ProcessProofs.inversion_eq.
      * rewrite <- HP.
        Actor.Map.Tactics.compare_in_next.
        + ProcessProofs.inversion_eq.
          constructor; auto.
          { eapply IHC1; eauto.
            f_equiv.
            erewrite Pattern.wf_eq; eauto.
          }
          { eapply IHC2; eauto. reflexivity. }
        + apply Process.EPPDelay; auto.
          eapply IHC2; eauto. reflexivity.
      * Actor.simplify; ProcessProofs.inversion_eq; auto with epp_db.
      * auto with epp_db.
      * constructor; eauto with epp_db.
      * Actor.simplify; ProcessProofs.inversion_eq; auto with epp_db.
      * Actor.simplify; ProcessProofs.inversion_eq; auto with epp_db.
      * rewrite <- HP; clear HP.
        Actor.simplify;
        try Actor.Map.Tactics.compare_in_next.
        + econstructor; auto; try reflexivity.
          { eapply IHC1; eauto. reflexivity. }
          { eapply IHC2; eauto. reflexivity. }
        + econstructor; auto; try reflexivity; auto.
          { eapply IHC1; eauto. reflexivity. }
          { eapply IHC2; eauto. reflexivity. }
        + econstructor; auto; try reflexivity; auto.
    Qed. 

End Process.

Module Label.

    Lemma epp_nonempty_in : forall D0 T cfg T' cfg' l,
      EPP.Label.epp D0 T cfg T' cfg' l <> Process.Label.Epsilon ->
      Actor.FSet.In D0 (Choreography.Label.actors l).
    Proof.
      intros; destruct l; simpl in *;
        Actor.simplify.
      destruct (Actor.Map.FSetProofs.in_dec D0 t0) as [Hin | Hin];
        try contradiction.
      right; auto.
    Qed.


    Lemma epp_nonempty_in' : forall D0 T cfg T' cfg' l,
      ~ Actor.FSet.In D0 (Choreography.Label.actors l) ->
      EPP.Label.epp D0 T cfg T' cfg' l = Process.Label.Epsilon.
    Proof.
      intros.
      (assert (Hcontra : ~ EPP.Label.epp D0 T cfg T' cfg' l <> Process.Label.Epsilon)).
      { intros Hcontra. apply H. eapply epp_nonempty_in; eauto. }
      destruct (EPP.Label.epp D0 T cfg T' cfg' l); auto;
        contradict Hcontra; discriminate.
     Qed.


End Label.

