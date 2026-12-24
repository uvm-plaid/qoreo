From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Network EPP Proofs Shape.

From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms (* for Proper *).
Require Import Stdlib.Program.Equality.

Module Label := Choreography.Label.
Module Choreography := Choreography.Choreography.

From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Require Import Stdlib.Structures.Equalities.
Import Actor.Map.Tactics.

Import ChorEnv.Notation.
Open Scope qoreo_scope.


Lemma actors_subst_eq : forall C σ,
  Actor.FSet.Equal
    (EPP.Choreography.actors (Choreography.subst σ C))
    (EPP.Choreography.actors C).
Admitted.


Lemma remove_domain_eq : forall p X (σ : ChorEnv.t X) A,
  Var.Map.Equal
    (Choreography.Pattern.remove_domain p σ !! A)
    (Var.Map.setminus (Expr.Pattern.vars (EPP.Pattern.epp A p)) (σ !! A)).
  intros p.
  induction p as [B p | | p1 IH1 p2 IH2]; intros ? ? ?.
    + simpl. autorewrite with var_db.
      Actor.Map.Proofs.compare A B.
      { reflexivity. }
      { simpl. rewrite Var.Map.FSetProofs.setminus_empty. reflexivity. }
    + simpl. rewrite Var.Map.FSetProofs.setminus_empty. reflexivity.
    + simpl. rewrite IH1. rewrite IH2.
      Var.simplify.
Qed.

Ltac compare_in_next :=
  match goal with
  | [ |- context[Actor.Map.FSetProofs.in_dec ?A ?X]] =>
    let Hin := fresh "Hin" in
    destruct (Actor.Map.FSetProofs.in_dec A X)
      as [Hin | Hin]
  end.

(********************)
(* Lemmas about EPP *)
(********************)

Lemma epp_subst : forall C s A σ,
  Shape.Choreography.WellFormed C s ->
  Network.Process.Equal
    (EPP.Process.epp A (Choreography.subst σ C) s)
  (* Note, since SendIf has an FSet of actors in it, equality must be replaced by something that respects equivalence of actor sets i.e. Equal relation *)
    (Network.Process.subst (σ!!A) (EPP.Process.epp A C s)).
Proof.
  induction C; intros; simpl; auto.
  * inversion H; subst; clear H.
    compare_in_next;
      rewrite actors_subst_eq in *;
      compare_in_next; try contradiction;
      simpl.
    + 
      erewrite Shape.Pattern.wf_eq; eauto.
      rewrite IHC1, IHC2; auto.
      apply Network.Process.CLetIn; try reflexivity.
      f_equiv.
      rewrite remove_domain_eq.
      reflexivity.
    + rewrite IHC2; auto.
      rename t into p.
      f_equiv; auto.

      rewrite remove_domain_eq.
      
      assert (~ Actor.FSet.In A (Choreography.Pattern.actors p)).
      {
        erewrite Shape.Pattern.wf_actors; eauto.
        intros Hin'.
        eapply Shape.Choreography.wf_actors in Hin';
          eauto.
      }

      assert (Hp : EPP.Pattern.epp A p = Shape.Pattern.unit s1).
      {
        apply EPP.Process.project_nonparticipant_pattern_to_unit; auto.
      }
      rewrite Hp.
      assert (Hvars : Var.FSet.Equal (Expr.Pattern.vars (Shape.Pattern.unit s1)) Var.FSet.empty).
      { 
        apply Shape.Pattern.vars_unit.
      }
        
      rewrite Hvars.
      rewrite Var.Map.FSetProofs.setminus_empty.
      reflexivity.
      
  * Actor.simplify.
  * reflexivity.
  * inversion H; subst; clear H.
    rewrite IHC1, IHC2; auto; try reflexivity.
  * Actor.simplify.
  * Actor.simplify.
  * 
    rename t into B.
    inversion H; subst; clear H.
    simpl.
    Actor.simplify.
    { (* A = B *)
      rewrite IHC1, IHC2; auto.
      simpl.
      repeat rewrite actors_subst_eq.
      reflexivity.
    }
    compare_in_next; Actor.simplify.
    {
      rewrite IHC1, IHC2; auto.
      compare_in_next. 
      2:{ Actor.simplify. exfalso.
        repeat rewrite actors_subst_eq in *.
        apply Hin. split; auto.
      }
      Actor.simplify.
    }
    {
      repeat rewrite actors_subst_eq in *.
      compare_in_next. 
      { Actor.simplify. }
      Actor.simplify.
      rewrite Shape.Process.subst_unit.
      reflexivity.
    }
Qed.

Lemma epp_not_in : forall C s A,
  Shape.Choreography.WellFormed C s ->
  ~ Actor.FSet.In A (Choreography.actors C) ->
  Network.Process.Equal
    (EPP.Process.epp A C s)
    (Shape.Process.unit s).
Proof.
  intros ? ? ? HWT.
  induction HWT; simpl; intros Hin; auto.
  * simpl in *. Actor.simplify.
    
    erewrite EPP.Process.project_nonparticipant_pattern_to_unit; eauto.
    replace (Shape.Pattern.shape p) with s1.
    2:{
      erewrite Shape.Pattern.wf_eq; eauto.
    }
    compare_in_next; try contradiction.
    rewrite IHHWT2; auto.
    reflexivity.

  * Actor.simplify.
  * reflexivity.
  * Actor.simplify. 
    rewrite IHHWT1, IHHWT2; auto.
    reflexivity.
  * Actor.simplify.
  * Actor.simplify.
  * Actor.simplify.
    compare_in_next; Actor.simplify.
Qed.


(* this is equiv not equal because of
  (Ret v1, Ret v2) -eps-> Ret (v1,v2) *)
Lemma epp_value : forall V,
  Choreography.Val V ->
  forall B s, Shape.Choreography.WellFormed V s ->
  exists v, 
    Network.Process.Equiv
      (EPP.Process.epp B V s)
      (Network.Process.Ret v)
    /\ Expr.Val v.
Proof.
  intros V HV.
  induction HV; intros B s HWT; simpl.
  * Actor.simplify.
    { eexists; split; eauto. reflexivity. }
    { eexists; split. reflexivity. constructor. }
  * eexists; split. reflexivity. constructor.
  * inversion HWT; subst; clear HWT.
    ChorEnv.specialize_with B.

    Var.simplify.
    destruct (IHHV1 B s1) as [v1' [IHV1 ?]]; auto.
    destruct (IHHV2 B s2) as [v2' [IHV2 ?]]; auto.
    exists (Expr.Pair v1' v2').
    split.
    { rewrite IHV1, IHV2. apply Process.equiv_of_R. constructor. }
    { constructor; auto. }
Qed.


(***********************************)
(* Lemmas about choreographic step *)
(***********************************)

Lemma step_actors_subset : forall C T ρ l C' T' ρ',
  Choreography.step C T ρ l C' T' ρ' ->
  Actor.FSet.Subset
      (Choreography.actors C')
      (Choreography.actors C).
Admitted.

(* TODO: move to Choreography.v *)
#[global] Instance substProper :
  Proper (ChorEnv.Equal ==> eq ==> eq) Choreography.Choreography.subst.
Proof.
  intros s1 s2 Hs ? C ?; subst.
  revert s1 s2 Hs.
  induction C; intros ? ? Hs; simpl; auto.
  * erewrite IHC1; eauto.
    erewrite IHC2; eauto.
    rewrite Hs. reflexivity.
  * rewrite Hs. reflexivity.
  * erewrite IHC1; eauto.
    erewrite IHC2; eauto.
  * rewrite Hs. reflexivity.
  * erewrite IHC1; eauto.
    erewrite IHC2; eauto.
    rewrite Hs. reflexivity.
Qed.


Module EquivStep.
  (*
      P1 -eps-> P1' -l-> P2' -eps-> P0
                                    ^
                                  eps
                                    |
                                    P2
  *)
  Record t P1 l P2 : Prop :=
  equiv_step {
    pre_step : Process.t;
    post_step : Process.t;
    tgt : Process.t;
    pre_equiv : Network.Process.Equiv P1 pre_step;
    step : Network.Process.step pre_step l post_step;
    post_equiv : Network.Process.Equiv post_step tgt;
    tgt_equiv : Network.Process.Equiv P2 tgt
  }.

  Lemma process_step : forall P1 l P2,
    Network.Process.step P1 l P2 ->
    EquivStep.t P1 l P2.
  Proof.
    intros.
    apply equiv_step with
      (pre_step := P1)
      (post_step := P2)
      (tgt := P2);
      auto; reflexivity.
  Qed.


  #[global] Instance equiv_step_Proper :
    Proper (Network.Process.Equal ==> Process.Label.Equiv ==> Network.Process.Equal ==> iff) EquivStep.t.
  Admitted.


  Lemma equiv_step_left : forall P1 P1' l P2,
    Network.Process.Equiv P1 P1' ->
    EquivStep.t P1' l P2 ->
    EquivStep.t P1 l P2.
  Admitted.

  (* Maybe: a more general lemma about Cong.t *)
  Lemma equiv_confluent : forall P P1 P2,
    Network.Process.Equiv P P1 ->
    Network.Process.Equiv P P2 ->
    exists P0, 
      Network.Process.Equiv P1 P0 /\
      Network.Process.Equiv P2 P0.
  Admitted.

  Lemma equiv_step_right : forall P1 l P2 P2',
    Network.Process.Equiv P2 P2' ->
    EquivStep.t P1 l P2' <->
    EquivStep.t P1 l P2.
  Proof.
    intros ? ? ? ? Hequiv.
    split.
    * intros [? ? ? ? ? ? ?].
      (* P2 -eps-> P2' -eps-> tgt *)
      apply equiv_step with
        (pre_step := pre_step)
        (post_step := post_step)
        (tgt := tgt);
        auto.
        rewrite Hequiv; auto.
    * intros [? ? ? ? ? ? ?].
      (* P2 -eps-> P2' *)
      (* P2 -eps-> tgt *)
      destruct (equiv_confluent P2 P2' tgt)
        as [P0 [HP2' Htgt]];
        auto.
      apply equiv_step with
        (pre_step := pre_step)
        (post_step := post_step)
        (tgt := P0);
        auto.
        rewrite post_equiv. auto.
  Qed.


  Lemma equiv_step_proper : forall P1 P1' l1 P2 P2' l2,
    Network.Process.Equiv P1 P1' ->
    EquivStep.t P1' l1 P2' ->
    Network.Process.Equiv P2 P2' ->
    Process.Label.Equiv l1 l2 ->
    EquivStep.t P1 l2 P2.
  Proof.
    intros ? ? ? ? ? ? H1 Hstep H2 Hl.
    destruct Hstep as [P1'' P2'' P0 H1' Hstep H2'' H2'].
    apply equiv_step with
        (pre_step := P1'')
        (post_step := P2'')
        (tgt := P0).
    * rewrite H1. auto.
    * rewrite <- Hl. auto.
    * rewrite H2''. reflexivity.
    * rewrite H2. auto. 
  Qed.

  Lemma let_in_C1 : forall p P1 P2 l p' P1' P2',
      EquivStep.t P1 l P1' ->
      Network.Process.Equal P2 P2' ->
      p = p' ->
      EquivStep.t (Network.Process.LetIn p P1 P2)
                  l
                  (Network.Process.LetIn p' P1' P2').
  Proof.
    intros p P1 P2 l p' P1' P2' Hstep HP2 ?; subst.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H1'].
    (* P1 ->eps P0 -l-> P0' ->eps P1' *)
    apply equiv_step with
        (pre_step := (Network.Process.LetIn p' P0 P2))
        (post_step := (Network.Process.LetIn p' P0' P2))
        (tgt := (Network.Process.LetIn p' P0'' P2)).

    * rewrite H0. reflexivity.
    * apply Network.Process.LetInC; auto.
      reflexivity.
    * symmetry in HP2.
      f_equiv; auto.
    * symmetry in HP2.
      apply Process.equal_implies_equiv in HP2.
      rewrite HP2.
      rewrite H1'.
      reflexivity.
  Qed.

  Lemma let_in_C1' : forall p P1 P2 l P2' s,
      EquivStep.t P1 l (Shape.Process.unit s) ->
      p = Shape.Pattern.unit s ->
      Network.Process.Equiv P2 P2' ->
      EquivStep.t (Network.Process.LetIn p P1 P2)
                  l
                  P2'.
  Proof.
    intros.
    rewrite equiv_step_right; eauto.

    rewrite equiv_step_right
      with (P2 := (Process.LetIn (Shape.Pattern.unit s) (Shape.Process.unit s) P2)).
    2:{
      eapply Shape.Process.let_in_unit_equiv_.
    }
    eapply let_in_C1; auto; try reflexivity.
  Qed.
    

  Lemma let_in_C2 : forall p P1 P2 l P2' s,
    EquivStep.t P2 l P2' ->
    Network.Process.Equiv P1 (Shape.Process.unit s) ->
    p = Shape.Pattern.unit s ->
    EquivStep.t (Network.Process.LetIn p P1 P2)
                l
                (Network.Process.LetIn p P1 P2').
  Proof.
    intros p P1 P2 l P2' s Hstep H1 Hp; subst.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H0''].

    apply equiv_step with
        (pre_step := P0)
        (post_step := P0')
        (tgt := P0'');
      auto.

    * rewrite H1.
      rewrite Shape.Process.let_in_unit_equiv; eauto.
      reflexivity.
    * rewrite H1.
      rewrite Shape.Process.let_in_unit_equiv; auto.
      reflexivity.
  Qed.

  Lemma let_in_C2' :forall p P1 P2 l P2' s,
    EquivStep.t P2 l P2' ->
    Network.Process.Equiv P1 (Shape.Process.unit s) ->
    p = Shape.Pattern.unit s ->
    EquivStep.t (Network.Process.LetIn p P1 P2)
                l
                P2'.
  Proof.
    intros p P1 P2 l P2' s Hstep H1 Hp; subst.
    eapply equiv_step_proper; eauto;
      try reflexivity.
    rewrite H1.
    apply Shape.Process.let_in_unit_equiv_.
  Qed.


  Lemma pair_C1 : forall P1 P2 l P1' P2',
      EquivStep.t P1 l P1' ->
      Network.Process.Equal P2 P2' ->
      EquivStep.t (Network.Process.Pair P1 P2)
                  l
                  (Network.Process.Pair P1' P2').
  Proof.
    intros P1 P2 l P1' P2' Hstep HP2.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H0''].
    (* P1 ->eps P0 -l-> P0' ->eps P1' *)

    apply equiv_step with
          (pre_step := (Network.Process.Pair P0 P2))
          (post_step := (Network.Process.Pair P0' P2))
          (tgt := (Network.Process.Pair P0'' P2));
        auto.
    
    * rewrite H0. reflexivity.
    * apply Network.Process.PairC1; auto.
      reflexivity.
    * f_equiv. rewrite H0'; reflexivity.
    * rewrite H0''.
      symmetry in HP2. 
      apply Process.equal_implies_equiv in HP2.
      rewrite HP2.
      reflexivity.
  Qed.

  Lemma pair_C2 : forall P1 P2 l P1' P2' v,
      EquivStep.t P2 l P2' ->
      Expr.Val v ->
      Network.Process.Equiv P1 (Network.Process.Ret v) ->
      Network.Process.Equiv P1' (Network.Process.Ret v) ->
      EquivStep.t (Network.Process.Pair P1 P2)
                  l
                  (Network.Process.Pair P1' P2').
  Proof.
    intros P1 P2 l P1' P2' v Hstep Hv HP1 HP2.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H0''].
    
    apply equiv_step with
          (pre_step := Network.Process.Pair (Network.Process.Ret v) P0)
          (post_step := Network.Process.Pair (Network.Process.Ret v) P0')
          (tgt := Network.Process.Pair (Network.Process.Ret v) P0'');
        auto.

    * rewrite HP1. rewrite H0. reflexivity.
    * apply Network.Process.PairC2; auto.
    * rewrite H0'. reflexivity. 
    * rewrite H0''.
      f_equiv.
      auto.
  Qed.

  Lemma step_label_subset : forall C T cfg l C' T' cfg',
    Choreography.step C T cfg l C' T' cfg' ->
    Actor.FSet.Subset
        (Choreography.Label.actors l)
        (Choreography.actors C).
  Admitted.

  (*
  Fixpoint multi_step (l : list Process.Label.t) P P' :=
    match l with
    | [] => exists P0, Process.Equiv P P0 /\ Process.Equiv P' P0
    | [l0] => EquivStep.t P l0 P'
    | l0::l' => exists P0, EquivStep.t P l0 P0 /\ multi_step l' P0 P'
    end.
    *)

  Definition label_relation (l : Label.t) T ρ T' ρ' (A : Actor.t) P P' :=
    (*multi_step (EPP.Label.epp A T ρ T' ρ' l) P P'.*)
    match EPP.Label.epp A T ρ T' ρ' l with
    | Some l0 => EquivStep.t P l0 P'
    | None => exists P0, Process.Equiv P P0 /\ Process.Equiv P' P0
    end.


      (* may be a completeness challenge here since there are two steps that a self-send must take *)

  Lemma step_epp_equiv_step : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0 l0,
    (* do not support equiv steps or EPR self-send *)
    EPP.Label.epp D0 T ρ T' ρ' l = Some l0 ->
    
    EquivStep.t (EPP.Process.epp D0 C s) l0 (EPP.Process.epp D0 C' s).
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep;
      intros s HWF D0 l0 Hl0; simpl in *;
      inversion HWF; subst; clear HWF;
      try (inversion Hl0; subst; clear Hl0; auto; fail).
    
    * 
      assert (IH : EquivStep.t (EPP.Process.epp D0 C1 s1)
                      l0
                      (EPP.Process.epp D0 C1' s1)).
      { eapply IHHstep; eauto. }

      replace (Shape.Pattern.shape p) with s1 in *.
      2:{ erewrite Shape.Pattern.wf_eq; eauto. }

      (* Since [l]D0 = Some l0, it must be the case that
          D0 ∈ actors(l) ⊆ actors(C1)
      *)
      assert (Hin_l : Actor.FSet.In D0 (Choreography.Label.actors l)).
      {
        eapply EPP.Label.epp_nonempty_in; eauto.
        rewrite Hl0; discriminate.
      }
      assert (Hin_C1 : Actor.FSet.In D0 (Choreography.actors C1)).
      {
        eapply step_label_subset; eauto.
      }

      compare_in_next; try contradiction.
      (* A ∈ C1 *)
      compare_in_next.
        ++ (* A ∈  C1' *)
          eapply let_in_C1; eauto;
            try reflexivity.
        ++ (* A ∉ C1' *)
          assert (HWF' : Shape.Choreography.WellFormed C1' s1).
          {
            erewrite <- Shape.Choreography.wf_preservation;
                eauto.
          }
          eapply let_in_C1'; eauto; try reflexivity.
          2:{
              apply EPP.Process.project_nonparticipant_pattern_to_unit;
                eauto.
              erewrite Shape.Pattern.wf_actors;
                eauto.
              erewrite Shape.Choreography.wf_actors; eauto.
          }
          (* Must be the case that C1 -eps-> unit *)
          rewrite equiv_step_right; eauto.
          apply Process.equal_implies_equiv.
          apply epp_not_in; eauto.
          
    * inversion H6; subst; clear H6.
      inversion H8; subst; clear H8.
      simpl in Hl0.
      Actor.simplify.
      compare_in_next; Actor.simplify.
      inversion Hl0; subst; clear Hl0.

      apply process_step.
      constructor; auto.
      rewrite epp_subst; auto.
      autorewrite with var_db.
      Actor.simplify.

      
    * (* We know that A∉Actors(C1) therefore it should be the case
        that [[C1]]_A == ()
        *)
      assert (Hin_l : Actor.FSet.In D0 (Choreography.Label.actors l)).
      { eapply EPP.Label.epp_nonempty_in; eauto.
        rewrite Hl0; discriminate.
      }
      assert (Hin_C1 : ~ Actor.FSet.In D0 (Choreography.Choreography.actors C1)).
      { intros Hin. apply (H D0). Actor.simplify. }
      compare_in_next; try contradiction.

      eapply IHHstep; eauto.
      
    * Actor.simplify.
      inversion Hl0; subst; clear Hl0.
      apply process_step.
      constructor; auto.
      rewrite H0. ChorEnv.simplify.

    * apply EquivStep.pair_C1; try reflexivity.
      eapply IHHstep; eauto.

    * (* Because C1 is a value, [C1]_A = Ret v1 for a value v1. *) 
      rename H2 into HWF1, H4 into HWF2.
      apply epp_value with (B := D0) in HWF1; auto.
      destruct HWF1 as [v [Hv Hval]].
      eapply EquivStep.pair_C2; eauto.

    * Actor.simplify.
      + (* D0 = B *) 
        inversion Hl0; subst; clear Hl0.
        apply process_step.
        constructor. rewrite H0.
        autorewrite with var_db. Actor.simplify.
      + (* D0 <> B *)
        inversion Hl0; subst; clear Hl0.
        apply process_step.
        constructor; auto. rewrite H0.
        autorewrite with var_db. Actor.simplify.

    * Actor.simplify; inversion Hl0; subst; clear Hl0.
      + apply process_step. constructor; auto.
      + apply process_step. constructor; auto.
      
    * (*EPR*)
      Actor.simplify; inversion Hl0; subst; clear Hl0.
      + (* A = B1 *)
        apply process_step.
        constructor; Actor.simplify.
        {
          replace (Config.dim cfg) with q1.
          2:{
            inversion H0; subst; clear H0; auto.
          }
          eapply Process.EPRB.
        }
        
      + (* A = B2 *)
        simpl.
        Actor.simplify.
        apply process_step.
        apply Process.PairC2; Actor.simplify.
        { constructor. }
        {
          replace (S (Config.dim cfg)) with q2.
          2:{
            inversion H0; subst; clear H0; auto.
          }
          eapply Process.EPRB.
        }

    * Actor.simplify.
      inversion Hl0; subst; clear Hl0.
      + apply process_step.
        constructor; eauto; try reflexivity.
        { rewrite H0. autorewrite with var_db. Actor.simplify. }

    * Actor.simplify;
        inversion Hl0; subst; clear Hl0.
      + apply process_step.
        constructor; eauto; try reflexivity.
        destruct b; reflexivity.
        rewrite H0. reflexivity.
      + destruct (Actor.Map.FSetProofs.in_dec D0 X)
          as [HinX | HinX]; [ | discriminate].
        inversion H2; subst; clear H2.
        rewrite H0 in HinX.
        Actor.simplify.
        compare_in_next; Actor.simplify.
        
        apply process_step.
        constructor; eauto; try reflexivity.
        destruct b; reflexivity.
  Qed.


  Lemma step_equiv_step : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0 l0,
    (* do not support equiv steps or EPR self-send *)
    EPP.Label.epp D0 T ρ T' ρ' l = Some l0 ->

    forall P P',
    Process.Equiv P (EPP.Process.epp D0 C s) ->
    Process.Equiv P' (EPP.Process.epp D0 C' s) ->
    
    EquivStep.t P l0 P'.
  Proof.
    intros ? ? ? ? ? ? ? Hstep ? Hs D0 l0 Hl0.
    intros P P' HP HP'.
    Search t.
    eapply equiv_step_left with (P1' := (EPP.Process.epp D0 C s));
      auto.
    erewrite <- equiv_step_right with (P2' := (EPP.Process.epp D0 C' s));
      auto.
    eapply step_epp_equiv_step; eauto.
  Qed.


  (* TODO: move to Expr.v*)
  Lemma expr_subst_Empty : forall e σ,
    Var.Map.Empty σ ->
    Expr.Substitution.subst σ e = e.
  Proof.
    induction e; intros σ Hσ;
      simpl; auto;
      try (Var.simplify; fail);
      try (
        try rewrite IHe1; auto;
        try rewrite IHe2; auto;
        try rewrite IHe3; auto;
        try rewrite IHe; auto;
        Var.simplify;
        fail
      ).
  Qed.

  (* TODO: move to process.v *)
  Lemma subst_Empty : forall P σ,
    Var.Map.Empty σ ->
    Process.subst σ P = P.
  Proof.
    induction P; intros σ Hempty;
      simpl; auto;
      try (rewrite expr_subst_Empty; auto; fail).
    * rewrite IHP1; auto.
      rewrite IHP2; auto.
      Var.simplify.
    * rewrite IHP1; auto.
      rewrite IHP2; auto.
    * rewrite expr_subst_Empty; auto.
      rewrite IHP1; auto.
      rewrite IHP2; auto.
    * rewrite IHP1; auto.
      rewrite IHP2; auto. 
  Qed.


  Lemma step_epp_equiv : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0,
    EPP.Label.epp D0 T ρ T' ρ' l = None ->
    
    Process.Equiv (EPP.Process.epp D0 C s) (EPP.Process.epp D0 C' s).
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep;
      intros s HWF D0 Hl0; simpl in *;
      inversion HWF; subst; clear HWF;
      try (inversion Hl0; subst; clear Hl0; auto; fail).
    * compare_in_next.
      + (* D0 ∈ C1 *)
        compare_in_next.
        - (* D0 ∈ C1' *)
          f_equiv.
          apply IHHstep; eauto.
          erewrite Shape.Pattern.wf_eq; eauto.
        - (* D0 ∉ C1' *)
          replace (Shape.Pattern.shape p) with s1.
          2:{ erewrite Shape.Pattern.wf_eq; eauto. }
          
          transitivity (Process.LetIn (EPP.Pattern.epp D0 p) (EPP.Process.epp D0 C1' s1) (EPP.Process.epp D0 C2 s)).
          {
            f_equiv. apply IHHstep; eauto.
          }
          assert (~ Actor.FSet.In D0 (Shape.actors s1)).
          {
            intros Hins.
            eapply Shape.Choreography.wf_actors in Hins; eauto.
            erewrite <- Shape.Choreography.wf_preservation; eauto.
          }
          assert (~ Actor.FSet.In D0 (Choreography.Pattern.actors p)).
          {
            rewrite Shape.Pattern.wf_actors; eauto.
          }
          eapply Shape.Process.let_in_unit_equiv.
          {
            Search EPP.Pattern.epp.
            eapply EPP.Process.project_nonparticipant_pattern_to_unit;
              eauto.
          }
          {
            apply Process.equal_implies_equiv.
            apply epp_not_in; eauto.
            erewrite <- Shape.Choreography.wf_preservation;
                eauto.
          }
      + (* D0 ∉ C1 *)
        assert (~ Actor.FSet.In D0 (EPP.Choreography.actors C1')).
        {
          intros Hin'.
          eapply step_actors_subset in Hin'; eauto.
        }
        compare_in_next; try contradiction.
        reflexivity.

    * Actor.simplify.
      inversion H8; subst; clear H8.
      compare_in_next; Actor.simplify; subst; try contradiction.
      eapply Process.equal_implies_equiv.
      erewrite epp_subst; eauto.
      ChorEnv.simplify.
      rewrite subst_Empty; auto.
      2:{ Var.simplify. }
      reflexivity.

    * inversion H6; subst; clear H6.
      inversion H8; subst; clear H8.
      compare_in_next.
      2:{
        repeat compare_in_next; Actor.simplify.
      }
      (* D0 ∈ v1 ∪ v2 *)
      etransitivity.
      { apply Process.equiv_of_R. constructor. }
      repeat compare_in_next.
      + reflexivity.
      + f_equiv.
        assert (~ Actor.FSet.In D0 (Shape.actors s2)).
        {
          intros Hins2.
          eapply Shape.Choreography.wf_actors in Hins2; eauto.
        }
        assert (~ Actor.FSet.In D0 (Choreography.Pattern.actors p2)).
        {
          rewrite Shape.Pattern.wf_actors; eauto.
        }
        eapply Shape.Process.let_in_unit_equiv.
        { eapply EPP.Process.project_nonparticipant_pattern_to_unit; 
            eauto.
        }
        {
          erewrite Shape.Pattern.wf_eq; eauto.
          apply Process.equal_implies_equiv.
          eapply epp_not_in; eauto.
        }
      + assert (~ Actor.FSet.In D0 (Shape.actors s0)).
        {
          intros Hins2.
          eapply Shape.Choreography.wf_actors in Hins2; eauto.
        }
        assert (~ Actor.FSet.In D0 (Choreography.Pattern.actors p1)).
        {
          rewrite Shape.Pattern.wf_actors; eauto.
        }
        eapply Shape.Process.let_in_unit_equiv.
        { eapply EPP.Process.project_nonparticipant_pattern_to_unit; 
            eauto.
        }
        {
          erewrite Shape.Pattern.wf_eq; eauto.
          apply Process.equal_implies_equiv.
          eapply epp_not_in; eauto.
        }
      + Actor.simplify.

    * inversion H4; subst; clear H4.
      compare_in_next; Actor.simplify.
      apply Process.equiv_of_R.
      constructor.
      
    * compare_in_next.
      + (* D0 ∈ C1 *) 
        f_equiv.
        apply IHHstep; auto.
      + (* D0 ∉ C1 *)
        apply IHHstep; auto.

    * Actor.simplify.
    * f_equiv.
      apply IHHstep; auto.
    * f_equiv.
      apply IHHstep; auto.
    * Actor.simplify.
    * Actor.simplify.
    * simpl. Actor.simplify.
    * Actor.simplify.
    * simpl; Actor.simplify.
      destruct (Actor.Map.FSetProofs.in_dec D0 X) as [HX | HX];
        try discriminate.
      rewrite H0 in HX.
      compare_in_next; try contradiction.
      apply Process.equal_implies_equiv.
      destruct b.
      + (* D0 ∉ C1 *) 
        erewrite epp_not_in; eauto; try reflexivity.
        Actor.simplify.
      + (* D0 ∉ C2 *) 
        erewrite epp_not_in; eauto; try reflexivity.
        Actor.simplify.
  Qed.



End EquivStep.


(*
Lemma local_step :forall C T ρ A C' T' ρ',
  Choreography.step C T ρ
    (Choreography.Label.Loc A)
    C' T' ρ' ->
  forall s, Shape.Choreography.WellFormed C s ->
  EquivStep.t
    (EPP.Process.epp A C s)
    (* could be zero steps? *)
    (Process.Label.Internal (T!!A) ρ (T'!!A) ρ')
    (EPP.Process.epp A C' s).
Proof.
  intros ? ? ? ? ? ? ? H.
  dependent induction H; intros ? HWT; simpl in *.

  * inversion HWT; subst; clear HWT.
    assert (IH : EquivStep.t (EPP.Process.epp A C1 s1)
                    (Process.Label.Internal (T!!A) cfg (T'!!A) cfg')
                    (EPP.Process.epp A C1' s1)).
    { eapply IHstep; eauto. }

    replace (Shape.Pattern.shape p) with s1.
    2:{ erewrite Shape.Pattern.wf_eq; eauto. }

    (* Because C1 -A-> C1', it must be the case that A ∈ C1 *)
    assert (Actor.FSet.In A (Choreography.actors C1)).
    {
      eapply step_label_subset; eauto.
      simpl; Actor.simplify.
    }

    compare_in_next; try contradiction.
    (* A ∈ C1 *)
    compare_in_next.
      ++ (* A ∈  C1' *)
        eapply let_in_C1; eauto;
          try reflexivity.
      ++ (* A ∉ C1' *)
        assert (HWF' : Shape.Choreography.WellFormed C1' s1).
        {
          erewrite <- Shape.Choreography.wf_preservation;
              eauto.
        }
        eapply let_in_C1'; eauto; try reflexivity.
        2:{
            apply EPP.Process.project_nonparticipant_pattern_to_unit;
              eauto.
            erewrite Shape.Pattern.wf_actors;
              eauto.
            erewrite Shape.Choreography.wf_actors; eauto.
        }
        (* Must be the case that C1 -eps-> unit *)
        rewrite equiv_step_right; eauto.
        apply Process.equal_implies_equiv.
        apply epp_not_in; eauto.
        

  * Actor.simplify.
    inversion HWT; subst; clear HWT.
    inversion H4; subst; clear H4.
    inversion H6; subst; clear H6.
    compare_in_next; Actor.simplify.

    apply process_step.
    constructor; auto.
    rewrite epp_subst; auto.
    autorewrite with var_db.
    Actor.simplify.

  * (* We know that A∉Actors(C1) therefore it should be the case
       that [[C1]]_A == ()
       *)
    inversion HWT; subst; clear HWT.
    assert (Hdisj : ~ Actor.FSet.In A (Choreography.Choreography.actors C1)).
    { intros Hin. apply (H0 A). Actor.simplify. }
    compare_in_next; try contradiction.

    eapply IHstep; eauto.
    
  * Actor.simplify.
    apply process_step.
    constructor; auto.
    rewrite H0. ChorEnv.simplify.

  * inversion HWT; subst; clear HWT.
    apply EquivStep.pair_C1; try reflexivity.
    eapply IHstep; eauto.

  * (* Because C1 is a value, [C1]_A = Ret v1 for a value v1. *) 
    inversion HWT; subst; clear HWT.
    rename H3 into HWF1, H5 into HWF2.
    apply epp_value with (B := A) in HWF1; auto.
    destruct HWF1 as [v [Hv Hval]].
    eapply EquivStep.pair_C2; eauto.

  * Actor.simplify.
    + (* A = B *) 
      apply process_step.
      constructor. rewrite H0.
      autorewrite with var_db. Actor.simplify.
    + (* A <> B *)
      apply process_step.
      constructor; auto. rewrite H0.
      autorewrite with var_db. Actor.simplify.
  * Actor.simplify.
    apply process_step.
    constructor; eauto; try reflexivity.
    rewrite H0. autorewrite with var_db. Actor.simplify.
Qed.


Lemma local_step_sound_neq : forall C T ρ C' T' ρ' A,
  Choreography.step C T ρ
    Choreography.Label.Epsilon
    C' T' ρ' ->
  forall s,
    Shape.Choreography.WellFormed C s ->
  Network.Process.Equiv
    (EPP.Process.epp A C s)
    (EPP.Process.epp A C' s).
Proof.
  intros ? ? ? ? ? ? ? H.
  dependent induction H; intros s HWF; subst; simpl;
    inversion HWF; subst; clear HWF.
  * 
    repeat compare_in_next.
    + (* in both *)
      rewrite IHstep; auto. reflexivity.
      erewrite Shape.Pattern.wf_eq; eauto.

    + (* A ∈ C1, A ∉ C1' *)
      eapply Shape.Process.let_in_unit_equiv.
      { apply EPP.Process.project_nonparticipant_pattern_to_unit; eauto. 
        Search Choreography.Pattern.actors.
        erewrite Shape.Pattern.wf_actors; eauto.
        Search Shape.actors.
        intros Hin1.
        eapply Shape.Choreography.wf_actors in Hin1;
          eauto.
        
      }
    + (* A ∉ C1, A ∈ C1' *) 
      exfalso.
      apply Hin.
      eapply step_actors_subset; eauto.
    + (* neither *) 
      reflexivity.
  * compare_in_next.
    + Actor.simplify.
      repeat compare_in_next.
      - (* in both *)
        apply Process.equiv_of_R. constructor.
      - (* A ∈ C1, A ∉ C2 *)
        admit.
      - (* A ∉ C1, A ∈ C2 *) 
      admit.
      - (* neither *) 
        exfalso.
        Actor.simplify.
    + Actor.simplify.
      repeat compare_in_next; try contradiction.
      reflexivity. 
      
  * compare_in_next.
    { contradict Hin.
      rewrite Actor.Map.FSetProperties.empty_iff.
      auto.
    }
    reflexivity.

  * compare_in_next; auto.
    rewrite IHstep; auto. reflexivity.
  * destruct s; try reflexivity.
    rewrite IHstep; auto. reflexivity.
  * destruct s; try reflexivity.
    rewrite IHstep; auto. reflexivity.
Admitted.


Lemma epp_in_pat : forall p x A,
  Var.FSet.In x (Expr.Pattern.vars (EPP.Pattern.epp A p))
  <->
  Choreography.Pattern.in_pat A x p = true.
Proof.
    induction p; intros x A; simpl; auto.
    * Actor.Map.Tactics.reduce_eq_dec; subst; auto.
      destruct (Var.Map.FSetProofs.in_dec x (Expr.Pattern.vars t0)) as [Hin | Hin].
      + Var.simplify.
      + Var.solve.
      + simpl.
        rewrite Var.Map.FSetProperties.empty_iff.
        intuition.
    * rewrite Var.Map.FSetProperties.empty_iff.
      intuition.
    * simpl. Var.simplify.
      destruct (Choreography.Pattern.in_pat A x p1) eqn:H1.
      { simpl. rewrite <- IHp1 in H1. Var.simplify. }
      destruct (Choreography.Pattern.in_pat A x p2) eqn:H2.
      { simpl. rewrite <- IHp2 in H2. Var.simplify. }
      assert (H1' : ~ Var.FSet.In x (Expr.Pattern.vars (EPP.Pattern.epp A p1))).
      { rewrite IHp1. rewrite H1. auto. }
      assert (H2' : ~ Var.FSet.In x (Expr.Pattern.vars (EPP.Pattern.epp A p2))).
      { rewrite IHp2. rewrite H2. auto. }
      Var.solve.
Qed.

*)

Lemma actors_subst : forall C σ,
    Choreography.actors (Choreography.subst σ C)
    = Choreography.actors C.
Proof.
    induction C; intros σ; simpl; auto;
      try rewrite IHC1;
      try rewrite IHC2;
      auto.
Qed.

(* same as epp_subst *)
(*
Lemma epp_subst : forall C B σ s,
    Network.Process.Equal
      (EPP.Process.epp B (Choreography.subst σ C) s)
      (Network.Process.subst (ChorEnv.find B σ) (EPP.Process.epp B C s)).
Proof.
    induction C; intros B σ s; simpl; auto;
        try (repeat Actor.Map.Tactics.reduce_eq_dec;
             subst; auto; fail).
    * (* LetIn *)
      Search Choreography.actors Choreography.subst.

      compare_in_next;
        try rewrite actors_subst_eq in *;
        compare_in_next; try contradiction.
      + Search EPP.Process.epp Choreography.subst.
      About epp_subst.
        erewrite epp_subst; eauto. 
      
      rewrite IHC1, IHC2.
      rename t into p.
      apply Network.Process.CLetIn; auto;
        try reflexivity.
      apply Network.Process.substProper;
        try reflexivity.
      rewrite remove_domain_eq.
      reflexivity.

    * Actor.simplify.
    * reflexivity.

    * destruct s; try reflexivity.
      rewrite IHC1, IHC2.
      reflexivity.
    * Actor.simplify.
    * Actor.simplify.

    * 
      repeat Actor.Map.Tactics.reduce_eq_dec;
        simpl; auto;
        repeat rewrite actors_subst;
        Actor.simplify.
      {
        rewrite IHC1, IHC2.
        apply Network.Process.CSendIf; auto;
          try reflexivity.
      }
      match goal with
      | [ |- context[Actor.Map.FSetProofs.in_dec ?A ?X]] =>
        destruct (Actor.Map.FSetProofs.in_dec A X)
          as [Hin | Hin]
      end; auto.
      2:{
        rewrite Shape.Process.subst_unit.
        reflexivity.
      }
      Actor.simplify.
      rewrite IHC1, IHC2.
      simpl.
      reflexivity.
Qed.
*)

(*

Lemma epp_val : forall A C,
    Choreography.Val C ->
    forall s,
    Network.Process.Val (EPP.Process.epp A C s).
Proof.
    intros ? C HC.
    induction HC; intros; simpl;
      try repeat constructor; auto.
    Actor.simplify; repeat constructor; auto.
    destruct s; auto; repeat constructor; auto.
Qed.
*)

(*
Lemma delay : forall A p C1 s1 P2 l P2',
  ~ Actor.FSet.In A (Choreography.Choreography.actors C1) ->
  Shape.Pattern.WellFormed p s1 ->
  Shape.Choreography.WellFormed C1 s1 ->

  EquivStep.t P2 l P2' ->
  equiv_step
    (Network.Process.LetIn (EPP.Pattern.epp A p) (EPP.Process.epp A C1 s1) P2)
    l
    (Network.Process.LetIn (EPP.Pattern.epp A p) (EPP.Process.epp A C1 s1) P2').
Proof.
    intros A p C1 s P2 l P2'.
    intros Hin Hp HWT Hequiv.

    assert (HC1 : Network.Process.Equiv (EPP.Process.epp A C1 s) (Shape.Process.unit s)).
    {
      apply Process.equal_implies_equiv.
      eapply epp_not_in; auto.
    }
    eapply EquivStep.let_in_C2; eauto.

    eapply EPP.Process.project_nonparticipant_pattern_to_unit; eauto.
    { erewrite Shape.Pattern.wf_actors; eauto.
      
      rewrite Shape.Choreography.wf_actors; eauto.
    }
Qed.

Lemma pair_delay : forall A C1 P2 l P2' s,
  Choreography.Val C1 ->
  Shape.Choreography.WellFormed C1 s ->
  EquivStep.t P2 l P2' ->
  equiv_step
    (Network.Process.Pair (EPP.Process.epp A C1 s) P2)
    l
    (Network.Process.Pair (EPP.Process.epp A C1 s) P2').
Proof.
    intros.
    eapply epp_value with (B := A) in H; eauto.
    destruct H as [v [Hequiv Hval]].
    eapply EquivStep.pair_C2; eauto.
Qed.


Lemma soundness_local : forall C A refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Label.Loc A) C' refs' cfg' ->
    forall s,
    Shape.Choreography.WellFormed C s ->
    EquivStep.t (EPP.Process.epp A C s)
      (Process.Label.Internal (refs!!A) cfg (refs'!!A) cfg')
      (EPP.Process.epp A C' s).
Proof.
    intros ? ? ? ? ? ? ? Hstep.
    dependent induction Hstep; intros s HWT; simpl.
    * inversion HWT; subst; clear HWT.
      repeat compare_in_next.
      + (* A ∈ C1 /\ A ∈ C1' *) 
        eapply EquivStep.let_in_C1; eauto; try reflexivity.
        apply IHHstep; auto.
        erewrite Shape.Pattern.wf_eq; eauto.

      + (* A ∈ C1, A ∉ C1' *)
        Search EquivStep.t Network.Process.LetIn.
        (* TODO: a version of EquivStep.let_in_C2 wihere P1 is equivalent to unit *)
        admit.
      + (* A ∉ C1, A ∈ C1' *)
        exfalso.
        Search EPP.Choreography.actors.
        apply Hin.
        eapply step_actors_subset; eauto.

      + (* A ∉ C1, A ∉ C1' *)
        admit (* no-op step *).

    * inversion HWT; subst; clear HWT.
      Actor.simplify.
      compare_in_next; Actor.simplify.
      rewrite epp_subst; auto.
      ChorEnv.simplify.
      apply process_step.
      apply Network.Process.LetInB; simpl; auto.
      reflexivity.

    * (* DELAY *)
      inversion HWT; subst; clear HWT.
      erewrite Shape.Pattern.wf_eq; eauto.
      compare_in_next.
      + (* A ∈ C1 *)
        exfalso.
        simpl in *.
        apply (H A).
        Actor.simplify.

      + (* A ∉ C1 *)
        eapply IHHstep; auto.
      (*
        eapply equiv_step_delay; eauto.
        { intros Hin1. apply (H A). simpl. Actor.simplify. }
         *)


    * Actor.simplify.
      rewrite H0. ChorEnv.simplify.
      apply process_step.
      constructor; auto.
    * inversion HWT; subst; clear HWT.
      apply EquivStep.pair_C1; try reflexivity.
      eapply IHHstep; eauto.
    
    * inversion HWT; subst; clear HWT.
      eapply EquivStep.pair_delay; eauto.

    * rewrite H0. ChorEnv.simplify; subst.
      { apply process_step. constructor; auto. }
      { apply process_step. constructor; auto. }
    * Actor.simplify.
      rewrite H0.
      ChorEnv.simplify.
      apply process_step.
      constructor; auto;
        reflexivity.
Admitted.

Lemma soundness_send : forall C A e B refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    forall s,
    Shape.Choreography.WellFormed C s ->
    A <> B ->
    EquivStep.t (EPP.Process.epp A C s) (Process.Label.Send e B) (EPP.Process.epp A C' s).
Proof.
  intros ? ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep; 
    intros s HWT Hneq; simpl.
  * inversion HWT; subst; clear HWT.
    erewrite Shape.Pattern.wf_eq; eauto.
    repeat compare_in_next.
    - eapply EquivStep.let_in_C1; eauto;
        try reflexivity.
    - admit.
    - exfalso. admit.
    - apply process_step.
      admit (* self send... *).

  * (* DELAY *)
    inversion HWT; subst; clear HWT.
    erewrite Shape.Pattern.wf_eq; eauto.
    simpl in *.
    compare_in_next.
    - exfalso.
      specialize (H A).
      Actor.simplify. 
    - apply IHHstep; auto.

  * inversion HWT; subst; clear HWT.
    eapply EquivStep.pair_C1; eauto; try reflexivity.
    
  * inversion HWT; subst; clear HWT.
    eapply EquivStep.pair_delay; eauto.
  
  * inversion HWT; subst; clear HWT.
    Actor.simplify.
    apply process_step.
    constructor; auto.
    
Admitted.

Lemma soundness_receive : forall C A e B refs cfg C' refs' cfg',
    A <> B ->
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    forall s,
    Shape.Choreography.WellFormed C s ->
    EquivStep.t (EPP.Process.epp B C s) (Process.Label.Receive A e) (EPP.Process.epp B C' s).
Proof.
  intros ? ? ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep; 
    intros s HWT; simpl.
  * inversion HWT; subst; clear HWT.
    erewrite Shape.Pattern.wf_eq; eauto.
    repeat compare_in_next.
    - eapply EquivStep.let_in_C1; eauto;
      try reflexivity.
    - admit.
    - exfalso. admit.
    - admit (* no-op? maybe a contradiction for B to .not occur in C1? *).
    
  * (* DELAY *)
    inversion HWT; subst; clear HWT.
    erewrite Shape.Pattern.wf_eq; eauto.

    compare_in_next.
    - eapply EquivStep.delay; eauto.
      { intros Hin1. apply (H0 B). simpl. Actor.simplify. }
    - apply IHHstep; auto. 

  * inversion HWT; subst; clear HWT.
    eapply EquivStep.pair_C1; eauto; try reflexivity.
    
  * inversion HWT; subst; clear HWT.
    eapply EquivStep.pair_delay; eauto.

  * Actor.simplify.
    apply process_step.
    constructor; auto.
Admitted.

Lemma expr_subst_empty :  forall e σ,
  Var.Map.Empty σ ->
  Expr.Substitution.subst σ e = e.
Proof.
  induction e; intros; simpl;
    auto;
    Var.simplify;
    try rewrite IHe;
    try rewrite IHe1;
    try rewrite IHe2;
    try rewrite IHe3;
    auto;
    Var.simplify.
Qed.

Lemma process_subst_empty :  forall P σ,
  Var.Map.Empty σ ->
  Network.Process.subst σ P = P.
Proof.
  induction P; intros; simpl; auto;
    try rewrite IHP1;
    try rewrite IHP2;
    try rewrite expr_subst_empty; auto.
  * Var.simplify.
Qed.

Lemma epp_step_equiv : forall C refs cfg l C' refs' cfg' D,
  Choreography.step C refs cfg l C' refs' cfg' ->
  ~ Actor.FSet.In D (Choreography.Label.actors l) ->
  forall s, Shape.Choreography.WellFormed C s ->
  Network.Process.Equiv
      (EPP.Process.epp D C s)
      (EPP.Process.epp D C' s).
Proof.
  intros ? ? ? ? ? ? ? ? Hstep Hin ? HWT.
  dependent induction Hstep; subst; simpl in *;
    try (Actor.simplify; fail);
    inversion HWT; subst; clear HWT.
  * repeat compare_in_next.
    - rewrite IHHstep; eauto. reflexivity.
      erewrite Shape.Pattern.wf_eq; eauto.
    - admit.
    - admit.
    - reflexivity. 
  * Actor.simplify.
    inversion H4; subst; clear H4.
    inversion H6; subst; clear H6.
    compare_in_next; Actor.simplify.
    transitivity (EPP.Process.epp D C s).
    2:{
      apply Process.equal_implies_equiv.
      rewrite epp_subst; auto.
      ChorEnv.simplify.
      rewrite process_subst_empty; auto with var_db.
      reflexivity.
    }
    reflexivity.

  * inversion H7; subst; clear H7.
    inversion H5; subst; clear H5.
    compare_in_next; Actor.simplify.
    + repeat compare_in_next.
      - apply Process.equiv_of_R. constructor.
      - etransitivity.
        { apply Process.equiv_of_R. constructor. }
        f_equiv.
        eapply Shape.Process.let_in_unit_equiv; eauto.
        {
          eapply EPP.Process.project_nonparticipant_pattern_to_unit; eauto.
          Search Choreography.Pattern.actors Shape.actors.
          rewrite Shape.Pattern.wf_actors; eauto.
          admit (* true *).
        }
        {
          admit (* true *).
        }
      - admit.
      - admit (* true *).
    + repeat compare_in_next; try contradiction.
      reflexivity. 
  * compare_in_next; Actor.simplify.
  * compare_in_next.
    { rewrite IHHstep; eauto. reflexivity. }
    { rewrite IHHstep; eauto. reflexivity. }

  * constructor; try reflexivity.
    eapply IHHstep; eauto.
  * constructor; try reflexivity. 
    eapply IHHstep; eauto.
  * Actor.simplify.
  * rewrite H0 in Hin; clear X H0.
    Actor.simplify.
    compare_in_next.
    { (* contradiction *)
      exfalso.
      apply H0.
      split; auto.
      Actor.simplify.
    }
    Actor.simplify.
    (* Since D∉C1, [C1]_D == unit_process
       same for [C2]_D
    *)
    assert (HC1 : Network.Process.Equal (EPP.Process.epp D C1 s) (Shape.Process.unit s)).
    { 
      eapply epp_not_in; eauto.
    } 
    assert (HC2 : Network.Process.Equal (EPP.Process.epp D C2 s) (Shape.Process.unit s)).
    { 
      eapply epp_not_in; eauto.
    }
    destruct b; apply Process.equal_implies_equiv.
    { rewrite HC1. reflexivity. }
    { rewrite HC2. reflexivity. }
Admitted.
*)

Definition network_equiv N N' := forall A P P',
  Actor.Map.MapsTo A P N ->
  Actor.Map.MapsTo A P' N' ->
  (* domains also need to be equal *)
  Network.Process.Equiv P P'.

Definition network_EquivStep N1 refs1 cfg1 l N2 refs2 cfg2 :=
  forall A P1 P2,
  Actor.Map.MapsTo A P1 N1 ->
  Actor.Map.MapsTo A P2 N2 ->
  EquivStep.label_relation l refs1 cfg1 refs2 cfg2 A P1 P2.




Lemma in_dec_elements : forall A X Z (z1 z2 : Z),
  (if Actor.Map.FSetProofs.in_dec A X 
  then z1 else z2)
  =
  (if SetoidList.InA_dec Actor.V.eq_dec A (Actor.FSet.elements X)
  then z1 else z2).
Admitted.

Definition update_on (X : Actor.FSet.t) C' s N :=
  Actor.FSet.fold (fun tgt N' => Actor.Map.add tgt (EPP.Process.epp tgt C' s) N') X N.
Lemma update_on_find : forall X A C' s N,
  Actor.Map.find A (update_on X C' s N) = 
    if Actor.Map.FSetProofs.in_dec A X
    then Some (EPP.Process.epp A C' s)
    else Actor.Map.find A N.
Proof.
  intros.
  rewrite in_dec_elements.
  unfold update_on.
  rewrite Actor.FSet.fold_1.
  remember (Actor.FSet.elements X) as ls eqn:Hls.
  clear X Hls.
  revert N s C' A.
  induction ls as [ | B ls]; 
    intros; auto.
  simpl. Actor.simplify.
  * (* A = B e*)
    rewrite IHls.
    destruct (SetoidList.InA_dec Actor.V.eq_dec A ls)
      as [Hin | Hin]; auto.
    Actor.simplify.
  * (* A <> B *)
    rewrite IHls.
    destruct (SetoidList.InA_dec Actor.V.eq_dec A ls)
      as [Hin | Hin]; auto.
    (* A ∉ ls *)
    Actor.simplify.
Qed.
#[global] Hint Rewrite update_on_find : map_db.
Lemma update_on_MapsTo : forall A P X C' s N,
  Actor.Map.MapsTo A P (update_on X C' s N)
  <->
  (Actor.FSet.In A X /\ P = EPP.Process.epp A C' s)
  \/
  (~ Actor.FSet.In A X /\ Actor.Map.MapsTo A P N).
Proof.
  intros.
  rewrite Actor.Map.Properties.F.find_mapsto_iff.
  rewrite update_on_find.
  destruct (Actor.Map.FSetProofs.in_dec A X)
    as [Hin | Hin].
  * split.
    + inversion 1; subst. tauto.
    + intros [[? ?] | [? ?]]; try contradiction.
      subst; auto.
  * split.
    + intros H. right. split; auto.
      Actor.solve.
    + intros [[? ?] | [? ?]]; try contradiction.
      Actor.solve.
Qed.

(*
Lemma step_send_state : forall C refs cfg A e B C' refs' cfg',
  Choreography.step C refs cfg
      (Choreography.Label.Send A e B)
      C' refs' cfg' ->
  Expr.Val e /\ ChorEnv.Equal refs' refs /\ cfg' = cfg.
Admitted.
*)

(*
Lemma network_soundness_send : forall C refs cfg A e B C' refs' cfg' N,

  Choreography.step C refs cfg
      (Choreography.Label.Send A e B)
      C' refs' cfg' ->
  forall s, Shape.Choreography.WellFormed C s ->
  EPP.Network.EPP_N s C N -> (* ∀ D, [C]_D -eps-> N[D] *)
  forall N', N' = (Actor.Map.add A (EPP.Process.epp A C' s)
         (Actor.Map.add B (EPP.Process.epp B C' s)
         N)) ->
  network_EquivStep N refs cfg
                    (Choreography.Label.Send A e B)
                    N' refs' cfg'
  (* N -eps-> N0 -send-> N0'
     N' -eps-> N0'
  *).
Proof.
  intros ? ? ? ? ? ? ? ? ? ?.
  intros Hstep.
  intros ? HWT HC.
  intros; subst.
  (* [C]_D -eps-> [C']_D *)
  assert (Hother : forall D, D <> A -> D <> B ->
            Network.Process.Equiv (EPP.Process.epp D C s)
                                  (EPP.Process.epp D C' s)).
  { 
    intros.
    eapply EquivStep.step_epp_equiv; eauto.
    simpl. Actor.simplify.  
  }

  rewrite Proofs.EPP_N_spec in HC.

  intros D0 P1 P2 HP1 HP2.
  unfold EquivStep.label_relation. simpl.


  Actor.Map.Tactics.compare A B.
  { (* A=B *)

    (* We know [C]_A -Send-> [C']_A *)
    assert (Hsend :
            Process.Equiv (EPP.Process.epp A C s)
                          (EPP.Process.epp A C' s)).
    {
      eapply EquivStep.step_epp_equiv; eauto.
      simpl. Actor.simplify.
    }

    Actor.simplify.
    + (* D0 = A *)
      simpl.
      destruct HP2 as [[? ?] | [? ?]]; try contradiction.
      subst.
      eexists. split; [ | reflexivity].
      rewrite <- Hsend.
      apply HC; auto.

    + (* D0 <> A *)
      simpl.
      destruct HP2 as [[? ?] | [? ?]]; subst; try contradiction.
      assert (P1 = P2).
      { eapply Actor.Map.Properties.F.MapsTo_fun; eauto. }
      subst.
      exists P2; split; reflexivity.
  }

  (* A <> B *)
  (* We know [C]_A -Send-> [C']_A *)
  assert (Hsend :
          EquivStep.t (EPP.Process.epp A C s)
                     (Process.Label.Send e B)
                     (EPP.Process.epp A C' s)).
  {
    eapply EquivStep.step_epp_equiv_step; eauto.
    simpl. Actor.simplify.
  }
  (* [C]_B -Recv-> [C']_B *)
  assert (Hrecv :
          EquivStep.t (EPP.Process.epp B C s)
                     (Process.Label.Receive A e)
                     (EPP.Process.epp B C' s)).
  {
    eapply EquivStep.step_epp_equiv_step; eauto.
    simpl. Actor.simplify.
  }

  assert (HP1' : Process.Equiv P1 (EPP.Process.epp D0 C s)).
  { eapply HC; eauto. }
  
  Actor.simplify.
  { (* D0 = A *)
    destruct HP2 as [[? ?] | [? HP2]]; try contradiction.
    subst.
    eapply EquivStep.step_equiv_step;
      eauto;
      try reflexivity.
    { simpl. Actor.simplify. }
  }
  { (* D0 = B *)
    destruct HP2 as [[? ?] | [? HP2]]; subst; try contradiction.
    destruct HP2 as [[? ?] | [? ?]]; subst; try contradiction.
    eapply EquivStep.step_equiv_step;
      eauto;
      try reflexivity.
    { simpl. Actor.simplify. }
  }
  { (* D0 <> B *)
    destruct HP2 as [[? ?] | [? HP2]]; 
      subst; try contradiction.
    destruct HP2 as [[? ?] | [? HP2]];
      subst; try contradiction.

    exists (EPP.Process.epp D0 C s). split.
    { rewrite HP1'; auto. reflexivity. }
    { eapply HC; auto. }
  }
Qed.
*)


Lemma step_epr_state : forall C T cfg A B C' T' cfg',
  Choreography.step C T cfg
      (Choreography.Label.EPR A B)
      C' T' cfg' ->
  forall q1 q2 T0 cfg0,
  ChorEnv.epr A B T cfg = (q1, q2, T0, cfg0) ->
  A <> B /\ ChorEnv.Equal T' T0 /\ cfg' = cfg0.
Admitted.

(*
Lemma network_soundness_epr : forall C refs cfg A B C' refs' cfg' N,

  Choreography.step C refs cfg
      (Choreography.Label.EPR A B)
      C' refs' cfg' ->
  forall s, Shape.Choreography.WellFormed C s ->
  EPP.Network.EPP_N s C N -> (* ∀ D, [C]_D -eps-> N[D] *)
  forall N', N' = (Actor.Map.add A (EPP.Process.epp A C' s)
         (Actor.Map.add B (EPP.Process.epp B C' s)
         N)) ->
  network_EquivStep N refs cfg
                    (Choreography.Label.EPR A B)
                    N' refs' cfg'.
Proof.
  intros C refs cfg A B C' refs' cfg' N Hstep s Hs HEPP_N ? ?;
    subst.
  intros D0 P P' HN HN'.
  unfold EquivStep.label_relation.
  simpl.
  rewrite Proofs.EPP_N_spec in HEPP_N.

  edestruct step_epr_state as [? [Hrefs' Hcfg']];
    eauto; try reflexivity.  

  (*Compare D0 to A and B *)
  Actor.simplify.
  * (* D0 = A <> B *)
    destruct HN' as [[? ?] | [? ?]]; subst; try contradiction.
    eapply EquivStep.step_equiv_step; eauto; try reflexivity.
    { simpl. Actor.simplify. }
    
  * (* D0 = B <> A *) 
    destruct HN' as [[? ?] | [? HN']]; subst; try contradiction.
    destruct HN' as [[? ?] | [? HN']]; subst; try contradiction.
    eapply EquivStep.step_equiv_step; eauto; try reflexivity.
    { simpl. Actor.simplify. }

  * (* D0 <> A, B *)
    destruct HN' as [[? ?] | [? HN']]; subst; try contradiction.
    destruct HN' as [[? ?] | [? HN']]; subst; try contradiction.
    exists (EPP.Process.epp D0 C' s).
    split; auto.
    {
      erewrite HEPP_N; eauto.
      eapply EquivStep.step_epp_equiv; eauto.
      { simpl. Actor.simplify. }
    }
    {
      erewrite HEPP_N; eauto.
      eapply EquivStep.step_epp_equiv; eauto.
      { simpl. Actor.simplify. }
    }
Qed.
*)

(*
Lemma step_if_state : forall C refs cfg A b tgts C' refs' cfg',
  Choreography.step C refs cfg
      (Choreography.Label.If A b tgts)
      C' refs' cfg' ->
  ~ Actor.FSet.In A tgts /\ ChorEnv.Equal refs' refs /\ cfg' = cfg.
Admitted.
*)

(*
Lemma network_soundness_if : forall C refs cfg A b tgts C' refs' cfg' N,

  Choreography.step C refs cfg
      (Choreography.Label.If A b tgts)
      C' refs' cfg' ->
  forall s, Shape.Choreography.WellFormed C s ->
  EPP.Network.EPP_N s C N -> (* ∀ D, [C]_D -eps-> N[D] *)
  forall N',
    N' = update_on (Actor.FSet.add A tgts) C' s N 
   ->
  network_EquivStep N refs cfg
                    (Choreography.Label.If A b tgts)
                    N' refs' cfg'.
Proof.
  intros ? ? ? ? ? ? ? ? ? ? Hstep.
  intros s HWF HEPP_N N' HN'.
  rewrite Proofs.EPP_N_spec in HEPP_N.

  intros D0 P P' HP HP'.
  unfold EquivStep.label_relation.
  simpl.
  subst.
  rewrite update_on_MapsTo in HP'.
  Actor.Map.Tactics.compare D0 A.
  { (* D0 = A*)
    assert (~ Actor.FSet.In D0 tgts).
    { eapply step_if_state in Hstep; eauto.
      destruct Hstep; auto.
    }
    destruct HP' as [[Hin HP'] | [Hin HP']];
      subst; Actor.simplify.
    eapply EquivStep.step_equiv_step;
        eauto; try reflexivity.
    { simpl. Actor.simplify. }
  }
  (* D0 <> A *)
  compare_in_next.
  { (* D0 ∈ tgts *)
    destruct HP' as [[Hin' HP'] | [Hin' HP']];
      subst; Actor.simplify.
    eapply EquivStep.step_equiv_step;
        eauto; try reflexivity.
    { simpl. Actor.simplify.
      compare_in_next; try contradiction;
      auto.
    }
  }
  { (* other *)
    assert (Actor.Map.MapsTo D0 P' N).
    { destruct HP' as [[Hin' HP'] | [Hin' HP']];
      Actor.simplify.
      { destruct Hin' as [? | ?]; subst; contradiction. }
    }
    eexists. split.
    2:{ eapply HEPP_N; eauto. }
    { eapply HEPP_N; auto. }
  }
Qed.
*)

(*
Lemma network_soundness_local : forall C refs cfg A C' refs' cfg' N,

  Choreography.step C refs cfg
      (Choreography.Label.Loc A)
      C' refs' cfg' ->
  forall s, Shape.Choreography.WellFormed C s ->
  EPP.Network.EPP_N s C N -> (* ∀ D, [C]_D -eps-> N[D] *)

  network_EquivStep N refs cfg
                    (Choreography.Label.Loc A)
                    (update_on (Actor.FSet.singleton A) C' s N) refs' cfg'.
Admitted.
*)

Lemma EPP_N_preservation : forall C refs cfg l C' refs' cfg',
  Choreography.step C refs cfg
      l
      C' refs' cfg' ->
  forall s, Shape.Choreography.WellFormed C s ->
  forall N,
  EPP.Network.EPP_N s C N ->
  EPP.Network.EPP_N s C' (update_on (Choreography.Label.actors l) C' s N).
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  intros s HWF N.
  intros HEPP_N.
  rewrite Proofs.EPP_N_spec in HEPP_N.
  rewrite Proofs.EPP_N_spec.
  intros D PD HD.
  rewrite update_on_MapsTo in HD.
  destruct HD as [[HIn HD] | [Hin HD]]; subst.
  * reflexivity.
  * erewrite HEPP_N; eauto.
    eapply EquivStep.step_epp_equiv; eauto.
    destruct (EPP.Label.epp D refs cfg refs' cfg' l) eqn:Hepp;
      auto.
    { exfalso. apply Hin.
      eapply EPP.Label.epp_nonempty_in; eauto.
      rewrite Hepp. discriminate.
    }
Qed.

Theorem soundness : forall l C C' refs cfg refs' cfg',
    Choreography.step C refs cfg l C' refs' cfg' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall N,
      (forall D, Actor.FSet.In D (Choreography.Label.actors l) -> Actor.Map.In D N) ->
      EPP.Network.EPP_N s C N ->
    exists N', network_EquivStep N refs cfg l N' refs' cfg'
              /\ EPP.Network.EPP_N s C'  N'.
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  intros s HWF N HWF_N HEPP_N.
  eexists. split.
  2:{
    eapply EPP_N_preservation; eauto.
  }

  intros D0 P P' HP HP'.
  rewrite update_on_MapsTo in HP'.
  unfold EquivStep.label_relation.
  rewrite Proofs.EPP_N_spec in HEPP_N.

  destruct l as [A e B | A B | A | | A b tgts ];
    simpl.

  * (* Send *)
    destruct HP' as [[Hin HP'] | [Hin HP']].
    + (* D0 ∈ {A,B} *)
      simpl in *.
      subst.
      Actor.simplify.
      - (* D0 = A = B *)
        eexists. split; [ | reflexivity].
        erewrite HEPP_N; eauto.
        eapply EquivStep.step_epp_equiv; eauto.
        { simpl. Actor.simplify. }
      - (* D0 = A <> B *)
        eapply EquivStep.step_equiv_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* D0 = B <> A *)
        eapply EquivStep.step_equiv_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* other *)
        destruct Hin; subst; contradiction.

    + (* D ∉ {A,B} *) 
      simpl in Hin.
      Actor.simplify.
      eexists. split.
      2:{ eapply HEPP_N; eauto. }
      eapply HEPP_N; eauto.

  * (*EPR*) 
    destruct HP' as [[Hin HP'] | [Hin HP']].
    + (* D0 ∈ {A,B} *)
      simpl in *.
      subst.
      Actor.simplify.
      - (* D0 = A = B *)
        exfalso.
        eapply step_epr_state in Hstep; eauto;
          try reflexivity.
        destruct Hstep as [? _].
        contradiction.
        
      - (* D0 = A <> B *)
        eapply EquivStep.step_equiv_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* D0 = B <> A *)
        eapply EquivStep.step_equiv_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* other *)
        destruct Hin; subst; contradiction.

    + (* D ∉ {A,B} *) 
      simpl in Hin.
      Actor.simplify.
      eexists. split.
      2:{ eapply HEPP_N; eauto. }
      eapply HEPP_N; eauto.

  * (* Loc *)
    destruct HP' as [[Hin HP'] | [Hin HP']].
    + (* D0 ∈ {A} *)
      simpl in *.
      subst.
      Actor.simplify.
      - (* D0 = A *)
        eapply EquivStep.step_equiv_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* other *)
        subst; contradiction.

    + (* D ∉ {A} *) 
      simpl in Hin.
      Actor.simplify.
      eexists. split.
      2:{ eapply HEPP_N; eauto. }
      eapply HEPP_N; eauto.

  * (* Epsilon *)
    destruct HP' as [[Hin HP'] | [Hin HP']].
    + (* D0 ∈ ∅ *)
      exfalso.
      simpl in *.
      rewrite Actor.Map.FSetProperties.empty_iff in Hin.
      contradiction.

    + (* D ∉ ∅ *) 
      simpl in Hin.
      eexists. split.
      2:{ eapply HEPP_N; eauto. }
      eapply HEPP_N; eauto.

  * (* If *) 
    destruct HP' as [[Hin HP'] | [Hin HP']].
    + (* D0 ∈ {A} ∪ tgts *)
      simpl in *.
      subst.
      Actor.simplify.
      - (* D0 = A *)
        eapply EquivStep.step_equiv_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* D0 <> A *)
        destruct Hin; subst; try contradiction.
        compare_in_next; try contradiction.
        eapply EquivStep.step_equiv_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify.
          compare_in_next; auto; try contradiction.
        }
    + (* D ∉ {A} ∪ tgts *) 
      simpl in Hin.
      Actor.simplify.
      compare_in_next; try contradiction.
      eexists. split.
      2:{ eapply HEPP_N; eauto. }
      eapply HEPP_N; eauto.

Qed.