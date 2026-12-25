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


(* TODO: move to Choreography proofs *)
Lemma actors_subst_eq : forall C σ,
  Actor.FSet.Equal
    (Choreography.actors (Choreography.subst σ C))
    (Choreography.actors C).
Proof.
  induction C; intros; simpl; Actor.simplify;
    try rewrite IHC1;
    try rewrite IHC2;
    try reflexivity.
Qed.

(* TODO: move to Base *)
Lemma remove_domain_eq : forall p X (σ : ChorEnv.t X) A,
  Var.Map.Equal
    (Choreography.Pattern.remove_domain p σ !! A)
    (Var.Map.setminus (Expr.Pattern.vars (EPP.Pattern.epp A p)) (σ !! A)).
Proof.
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
      apply Process.Cong.CBase.
      apply Network.Process.Cong.CLetIn; try reflexivity.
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


(* this is epsilon not equal because of
  (Ret v1, Ret v2) -eps-> Ret (v1,v2) *)
Lemma epp_value : forall V,
  Choreography.Val V ->
  forall B s, Shape.Choreography.WellFormed V s ->
  exists v, 
    Network.Process.Epsilon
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
    { rewrite IHV1, IHV2. apply Process.epsilon_of_R. constructor. }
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
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  induction Hstep; simpl;
    subst; simpl;
    try rewrite IHHstep;
    try reflexivity;
    try (intros D HD; Actor.simplify; fail).
  * rewrite actors_subst_eq.
    intros D HD.
    Actor.simplify.
  * destruct b.
    + intros D HD; Actor.simplify. 
    + intros D HD; Actor.simplify. 
Qed.



Module EpsilonStep.
  (*
      P1 -eps-> P1' -l-> P2' -eps-> P0
                                    ^
                                  eps
                                    |
                                    P2
  *)
  Record t P1 l P2 : Prop :=
  epsilon_step {
    pre_step : Process.t;
    post_step : Process.t;
    tgt : Process.t;
    pre_epsilon : Network.Process.Epsilon P1 pre_step;
    step : Network.Process.step pre_step l post_step;
    post_epsilon : Network.Process.Epsilon post_step tgt;
    tgt_epsilon : Network.Process.Epsilon P2 tgt
  }.

  Lemma process_step : forall P1 l P2,
    Network.Process.step P1 l P2 ->
    EpsilonStep.t P1 l P2.
  Proof.
    intros.
    apply epsilon_step with
      (pre_step := P1)
      (post_step := P2)
      (tgt := P2);
      auto; reflexivity.
  Qed.


  #[global] Instance epsilon_step_Proper :
    Proper (Network.Process.Equal ==> Process.Label.Epsilon ==> Network.Process.Equal ==> iff) EpsilonStep.t.
  Proof.
    intros P1 P1' H1 l l' Hl P2 P2' H2.
    split; inversion 1.
    * apply epsilon_step
       with (pre_step := pre_step)
            (post_step := post_step)
            (tgt := tgt);
        auto.
      + transitivity P1; auto.
        apply Process.equal_implies_epsilon.
        symmetry; auto.
      + rewrite <- Hl. auto.
      + transitivity P2; auto. 
        apply Process.equal_implies_epsilon.
        symmetry; auto.
    * apply epsilon_step
       with (pre_step := pre_step)
            (post_step := post_step)
            (tgt := tgt);
        auto.
      + transitivity P1'; auto.
        apply Process.equal_implies_epsilon; auto.
      + rewrite Hl. auto.
      + transitivity P2'; auto. 
        apply Process.equal_implies_epsilon; auto.
  Qed.


  Lemma epsilon_step_left : forall P1 P1' l P2,
    Network.Process.Epsilon P1 P1' ->
    EpsilonStep.t P1' l P2 ->
    EpsilonStep.t P1 l P2.
  Proof.
    intros P1 P1' l P2 Hequiv Hstep.
    destruct Hstep.
    apply epsilon_step
       with (pre_step := pre_step)
            (post_step := post_step)
            (tgt := tgt); auto.
    rewrite Hequiv. auto.
  Qed.

  

  Lemma epsilon_step_right : forall P1 l P2 P2',
    Network.Process.Epsilon P2 P2' ->
    EpsilonStep.t P1 l P2' <->
    EpsilonStep.t P1 l P2.
  Proof.
    intros ? ? ? ? Hequiv.
    split.
    * intros [? ? ? ? ? ? ?].
      (* P2 -eps-> P2' -eps-> tgt *)
      apply epsilon_step with
        (pre_step := pre_step)
        (post_step := post_step)
        (tgt := tgt);
        auto.
        rewrite Hequiv; auto.
    * intros [? ? ? ? ? ? ?].
      (* P2 -eps-> P2' *)
      (* P2 -eps-> tgt *)
      edestruct (Process.Confluence.epsilon_confluent P2 P2')
        as [P0 [HP2' Htgt]];
        eauto.
      apply epsilon_step with
        (pre_step := pre_step)
        (post_step := post_step)
        (tgt := P0);
        auto.
        rewrite post_epsilon. auto.
  Qed.


  Lemma epsilon_step_proper : forall P1 P1' l1 P2 P2' l2,
    Network.Process.Epsilon P1 P1' ->
    EpsilonStep.t P1' l1 P2' ->
    Network.Process.Epsilon P2 P2' ->
    Process.Label.Epsilon l1 l2 ->
    EpsilonStep.t P1 l2 P2.
  Proof.
    intros ? ? ? ? ? ? H1 Hstep H2 Hl.
    destruct Hstep as [P1'' P2'' P0 H1' Hstep H2'' H2'].
    apply epsilon_step with
        (pre_step := P1'')
        (post_step := P2'')
        (tgt := P0).
    * rewrite H1. auto.
    * rewrite <- Hl. auto.
    * rewrite H2''. reflexivity.
    * rewrite H2. auto. 
  Qed.

  Lemma let_in_C1 : forall p P1 P2 l p' P1' P2',
      EpsilonStep.t P1 l P1' ->
      Network.Process.Equal P2 P2' ->
      p = p' ->
      EpsilonStep.t (Network.Process.LetIn p P1 P2)
                  l
                  (Network.Process.LetIn p' P1' P2').
  Proof.
    intros p P1 P2 l p' P1' P2' Hstep HP2 ?; subst.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H1'].
    (* P1 ->eps P0 -l-> P0' ->eps P1' *)
    apply epsilon_step with
        (pre_step := (Network.Process.LetIn p' P0 P2))
        (post_step := (Network.Process.LetIn p' P0' P2))
        (tgt := (Network.Process.LetIn p' P0'' P2)).

    * rewrite H0. reflexivity.
    * apply Network.Process.LetInC; auto.
      reflexivity.
    * symmetry in HP2.
      f_equiv; auto.
    * symmetry in HP2.
      apply Process.equal_implies_epsilon in HP2.
      rewrite HP2.
      rewrite H1'.
      reflexivity.
  Qed.

  Lemma let_in_C1' : forall p P1 P2 l P2' s,
      EpsilonStep.t P1 l (Shape.Process.unit s) ->
      p = Shape.Pattern.unit s ->
      Network.Process.Epsilon P2 P2' ->
      EpsilonStep.t (Network.Process.LetIn p P1 P2)
                  l
                  P2'.
  Proof.
    intros.
    rewrite epsilon_step_right; eauto.

    rewrite epsilon_step_right
      with (P2 := (Process.LetIn (Shape.Pattern.unit s) (Shape.Process.unit s) P2)).
    2:{
      eapply Shape.Process.let_in_unit_epsilon_.
    }
    eapply let_in_C1; auto; try reflexivity.
  Qed.
    

  Lemma let_in_C2 : forall p P1 P2 l P2' s,
    EpsilonStep.t P2 l P2' ->
    Network.Process.Epsilon P1 (Shape.Process.unit s) ->
    p = Shape.Pattern.unit s ->
    EpsilonStep.t (Network.Process.LetIn p P1 P2)
                l
                (Network.Process.LetIn p P1 P2').
  Proof.
    intros p P1 P2 l P2' s Hstep H1 Hp; subst.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H0''].

    apply epsilon_step with
        (pre_step := P0)
        (post_step := P0')
        (tgt := P0'');
      auto.

    * rewrite H1.
      rewrite Shape.Process.let_in_unit_epsilon; eauto.
      reflexivity.
    * rewrite H1.
      rewrite Shape.Process.let_in_unit_epsilon; auto.
      reflexivity.
  Qed.

  Lemma let_in_C2' :forall p P1 P2 l P2' s,
    EpsilonStep.t P2 l P2' ->
    Network.Process.Epsilon P1 (Shape.Process.unit s) ->
    p = Shape.Pattern.unit s ->
    EpsilonStep.t (Network.Process.LetIn p P1 P2)
                l
                P2'.
  Proof.
    intros p P1 P2 l P2' s Hstep H1 Hp; subst.
    eapply epsilon_step_proper; eauto;
      try reflexivity.
    rewrite H1.
    apply Shape.Process.let_in_unit_epsilon_.
  Qed.


  Lemma pair_C1 : forall P1 P2 l P1' P2',
      EpsilonStep.t P1 l P1' ->
      Network.Process.Equal P2 P2' ->
      EpsilonStep.t (Network.Process.Pair P1 P2)
                  l
                  (Network.Process.Pair P1' P2').
  Proof.
    intros P1 P2 l P1' P2' Hstep HP2.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H0''].
    (* P1 ->eps P0 -l-> P0' ->eps P1' *)

    apply epsilon_step with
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
      apply Process.equal_implies_epsilon in HP2.
      rewrite HP2.
      reflexivity.
  Qed.

  Lemma pair_C2 : forall P1 P2 l P1' P2' v,
      EpsilonStep.t P2 l P2' ->
      Expr.Val v ->
      Network.Process.Epsilon P1 (Network.Process.Ret v) ->
      Network.Process.Epsilon P1' (Network.Process.Ret v) ->
      EpsilonStep.t (Network.Process.Pair P1 P2)
                  l
                  (Network.Process.Pair P1' P2').
  Proof.
    intros P1 P2 l P1' P2' v Hstep Hv HP1 HP2.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H0''].
    
    apply epsilon_step with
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
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep; simpl in *;
      try rewrite IHHstep;
      intros D Hin;
      Actor.simplify.
    * exfalso.
      rewrite Actor.Map.FSetProperties.empty_iff in Hin;
        auto.
    * destruct Hin; auto.
      right.
      rewrite H0 in H3.
      Actor.simplify.
  Qed.


  Definition label_relation (l : Label.t) T ρ T' ρ' (A : Actor.t) P P' :=
    (*multi_step (EPP.Label.epp A T ρ T' ρ' l) P P'.*)
    match EPP.Label.epp A T ρ T' ρ' l with
    | Some l0 => EpsilonStep.t P l0 P'
    | None => exists P0, Process.Epsilon P P0 /\ Process.Epsilon P' P0
    end.


  Lemma step_epp_epsilon_step : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0 l0,
    (* do not support equiv steps or EPR self-send *)
    EPP.Label.epp D0 T ρ T' ρ' l = Some l0 ->
    
    EpsilonStep.t (EPP.Process.epp D0 C s) l0 (EPP.Process.epp D0 C' s).
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep;
      intros s HWF D0 l0 Hl0; simpl in *;
      inversion HWF; subst; clear HWF;
      try (inversion Hl0; subst; clear Hl0; auto; fail).
    
    * 
      assert (IH : EpsilonStep.t (EPP.Process.epp D0 C1 s1)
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
          rewrite epsilon_step_right; eauto.
          apply Process.equal_implies_epsilon.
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

    * apply EpsilonStep.pair_C1; try reflexivity.
      eapply IHHstep; eauto.

    * (* Because C1 is a value, [C1]_A = Ret v1 for a value v1. *) 
      rename H2 into HWF1, H4 into HWF2.
      apply epp_value with (B := D0) in HWF1; auto.
      destruct HWF1 as [v [Hv Hval]].
      eapply EpsilonStep.pair_C2; eauto.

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


  Lemma step_epsilon_step : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0 l0,
    (* do not support equiv steps or EPR self-send *)
    EPP.Label.epp D0 T ρ T' ρ' l = Some l0 ->

    forall P P',
    Process.Epsilon P (EPP.Process.epp D0 C s) ->
    Process.Epsilon P' (EPP.Process.epp D0 C' s) ->
    
    EpsilonStep.t P l0 P'.
  Proof.
    intros ? ? ? ? ? ? ? Hstep ? Hs D0 l0 Hl0.
    intros P P' HP HP'.
    eapply epsilon_step_left with (P1' := (EPP.Process.epp D0 C s));
      auto.
    erewrite <- epsilon_step_right with (P2' := (EPP.Process.epp D0 C' s));
      auto.
    eapply step_epp_epsilon_step; eauto.
  Qed.



  (* TODO: move to process.v *)

  Lemma step_epp_epsilon : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0,
    EPP.Label.epp D0 T ρ T' ρ' l = None ->
    
    Process.Epsilon (EPP.Process.epp D0 C s) (EPP.Process.epp D0 C' s).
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
          eapply Shape.Process.let_in_unit_epsilon.
          {
            eapply EPP.Process.project_nonparticipant_pattern_to_unit;
              eauto.
          }
          {
            apply Process.equal_implies_epsilon.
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
      eapply Process.equal_implies_epsilon.
      erewrite epp_subst; eauto.
      ChorEnv.simplify.
      rewrite Process.subst_Empty; auto.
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
      { apply Process.epsilon_of_R. constructor. }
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
        eapply Shape.Process.let_in_unit_epsilon.
        { eapply EPP.Process.project_nonparticipant_pattern_to_unit; 
            eauto.
        }
        {
          erewrite Shape.Pattern.wf_eq; eauto.
          apply Process.equal_implies_epsilon.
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
        eapply Shape.Process.let_in_unit_epsilon.
        { eapply EPP.Process.project_nonparticipant_pattern_to_unit; 
            eauto.
        }
        {
          erewrite Shape.Pattern.wf_eq; eauto.
          apply Process.equal_implies_epsilon.
          eapply epp_not_in; eauto.
        }
      + Actor.simplify.

    * inversion H4; subst; clear H4.
      compare_in_next; Actor.simplify.
      apply Process.epsilon_of_R.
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
      apply Process.equal_implies_epsilon.
      destruct b.
      + (* D0 ∉ C1 *) 
        erewrite epp_not_in; eauto; try reflexivity.
        Actor.simplify.
      + (* D0 ∉ C2 *) 
        erewrite epp_not_in; eauto; try reflexivity.
        Actor.simplify.
  Qed.



End EpsilonStep.


Lemma actors_subst : forall C σ,
    Choreography.actors (Choreography.subst σ C)
    = Choreography.actors C.
Proof.
    induction C; intros σ; simpl; auto;
      try rewrite IHC1;
      try rewrite IHC2;
      auto.
Qed.


Definition network_epsilon N N' := forall A P P',
  Actor.Map.MapsTo A P N ->
  Actor.Map.MapsTo A P' N' ->
  (* do domains also need to be equal? *)
  Network.Process.Epsilon P P'.

Definition network_EpsilonStep N1 refs1 cfg1 l N2 refs2 cfg2 :=
  forall A P1 P2,
  Actor.Map.MapsTo A P1 N1 ->
  Actor.Map.MapsTo A P2 N2 ->
  EpsilonStep.label_relation l refs1 cfg1 refs2 cfg2 A P1 P2.



Lemma in_dec_elements : forall A X Z (z1 z2 : Z),
  (if Actor.Map.FSetProofs.in_dec A X 
  then z1 else z2)
  =
  (if SetoidList.InA_dec Actor.V.eq_dec A (Actor.FSet.elements X)
  then z1 else z2).
Proof.
  intros A X Z z1 z2.
  destruct (Actor.Map.FSetProofs.in_dec A X)
    as [Hin | Hin];
    rewrite Actor.Map.FSetProperties.elements_iff in Hin;
    destruct (SetoidList.InA_dec Actor.V.eq_dec A
                (Actor.FSet.elements X));
      try contradiction;
      auto.
Qed.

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


Lemma step_epr_state : forall C T cfg A B C' T' cfg',
  Choreography.step C T cfg
      (Choreography.Label.EPR A B)
      C' T' cfg' ->
  forall q1 q2 T0 cfg0,
  ChorEnv.epr A B T cfg = (q1, q2, T0, cfg0) ->
  A <> B /\ ChorEnv.Equal T' T0 /\ cfg' = cfg0.
Proof.
  intros ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep;
    intros ? ? ? ? Hcfg;
    try (eapply IHHstep; eauto; fail).
  split; auto.
  inversion Hcfg; subst; clear Hcfg.
  split; auto.
Qed.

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
    eapply EpsilonStep.step_epp_epsilon; eauto.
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
    exists N', network_EpsilonStep N refs cfg l N' refs' cfg'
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
  unfold EpsilonStep.label_relation.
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
        eapply EpsilonStep.step_epp_epsilon; eauto.
        { simpl. Actor.simplify. }
      - (* D0 = A <> B *)
        eapply EpsilonStep.step_epsilon_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* D0 = B <> A *)
        eapply EpsilonStep.step_epsilon_step; eauto;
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
        eapply EpsilonStep.step_epsilon_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* D0 = B <> A *)
        eapply EpsilonStep.step_epsilon_step; eauto;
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
        eapply EpsilonStep.step_epsilon_step; eauto;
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
        eapply EpsilonStep.step_epsilon_step; eauto;
          try reflexivity.
        { simpl. Actor.simplify. }
      - (* D0 <> A *)
        destruct Hin; subst; try contradiction.
        compare_in_next; try contradiction.
        eapply EpsilonStep.step_epsilon_step; eauto;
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