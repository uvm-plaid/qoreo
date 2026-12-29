From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Import Network EPP EPPProofs Proofs Shape.
From Qoreo.Network Require ProcessProofs.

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
        apply EPPProofs.Process.project_nonparticipant_pattern_to_unit; auto.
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
    
    erewrite EPPProofs.Process.project_nonparticipant_pattern_to_unit; eauto.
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
(*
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
*)
Lemma epp_value : forall V,
  Choreography.Val V ->
  forall B s, Shape.Choreography.WellFormed V s ->
  Process.Val (EPP.Process.epp B V s).
Admitted.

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
    Proper (Network.Process.Equal ==> Process.Label.Equiv ==> Network.Process.Equal ==> iff) EpsilonStep.t.
  Proof.
    intros P1 P1' H1 l l' Hl P2 P2' H2.
    split; inversion 1.
    * apply epsilon_step
       with (pre_step := pre_step)
            (post_step := post_step)
            (tgt := tgt);
        auto.
      + transitivity P1; auto.
        apply ProcessProofs.equal_implies_epsilon.
        symmetry; auto.
      + rewrite <- Hl. auto.
      + transitivity P2; auto. 
        apply ProcessProofs.equal_implies_epsilon.
        symmetry; auto.
    * apply epsilon_step
       with (pre_step := pre_step)
            (post_step := post_step)
            (tgt := tgt);
        auto.
      + transitivity P1'; auto.
        apply ProcessProofs.equal_implies_epsilon; auto.
      + rewrite Hl. auto.
      + transitivity P2'; auto. 
        apply ProcessProofs.equal_implies_epsilon; auto.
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
      edestruct (ProcessProofs.Confluence.epsilon_confluent P2 P2')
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
    Process.Label.Equiv l1 l2 ->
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
      apply ProcessProofs.equal_implies_epsilon in HP2.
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
      apply ProcessProofs.equal_implies_epsilon in HP2.
      rewrite HP2.
      reflexivity.
  Qed.

  Lemma pair_C2 : forall P1 P2 l P1' P2',
      EpsilonStep.t P2 l P2' ->
      Process.Val P1 ->
      Process.Equal P1 P1' ->
      EpsilonStep.t (Network.Process.Pair P1 P2)
                  l
                  (Network.Process.Pair P1' P2').
  Proof.
    intros P1 P2 l P1' P2' Hstep HP1 HP2.
    destruct Hstep as [P0 P0' P0'' H0 Hstep0 H0' H0''].
    rewrite HP2.

    apply epsilon_step with
          (pre_step := (Network.Process.Pair P1' P0))
          (post_step := (Network.Process.Pair P1' P0'))
          (tgt := (Network.Process.Pair P1' P0''));
        auto.

    * rewrite H0. reflexivity.
    * apply Process.PairC2; auto. rewrite <- HP2; auto.
      reflexivity.
    * rewrite H0'. reflexivity. 
    * rewrite H0''.
      f_equiv.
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



(* TODO: add to Actor.v or whatever *)
#[global] Hint Rewrite Actor.Map.FSetProperties.empty_iff : actor_db.


  Definition label_relation (l : Label.t) T ρ T' ρ' (A : Actor.t) P P' :=
    exists P0, Process.step P (EPP.Label.epp A T ρ T' ρ' l) P0
              /\ Process.Epsilon P0 P'.
    (*multi_step (EPP.Label.epp A T ρ T' ρ' l) P P'.*)
    (*
    match EPP.Label.epp A T ρ T' ρ' l with
    | Some l0 => EpsilonStep.t P l0 P'
    | None => exists P0, Process.Epsilon P P0 /\ Process.Epsilon P' P0
    end.
    *)

  Lemma step_epp_step : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0, Actor.FSet.In D0 (Choreography.Label.actors l) ->
    (* do not support equiv steps or EPR self-send *)
    
    exists P,
      Process.step (EPP.Process.epp D0 C s) 
      (EPP.Label.epp D0 T ρ T' ρ' l)
      P
      /\ Process.Epsilon P (EPP.Process.epp D0 C' s).
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep;
      intros s HWF D0 Hin; simpl in *;
      inversion HWF; subst; clear HWF.
    * (* C1 -l-> C1' *)
      Actor.Map.Tactics.compare_in_next.
      + (* D0 ∈ C1 *)
        Actor.Map.Tactics.compare_in_next.
        - (* D0 ∈ C1' *)
          erewrite Pattern.wf_eq; eauto.
          edestruct IHHstep as [P1 [IH IH']]; eauto.
          exists (Process.LetIn (Pattern.epp D0 p) P1 (Process.epp D0 C2 s)).
          split.
          2:{ rewrite IH'. reflexivity. }
          apply Process.LetInC; eauto; try reflexivity.
        - (* D0 ∉ C1' *) 
          erewrite Pattern.wf_eq in *; eauto.
          edestruct IHHstep as [P1 [IH IH']]; eauto.
          exists (Process.LetIn (Pattern.epp D0 p) P1 (Process.epp D0 C2 s)).
          split.
          {
            apply Process.LetInC; eauto; try reflexivity.
          }
          {
            rewrite IH'.
            eapply Process.let_in_unit_epsilon; eauto.
            {
              apply Process.project_nonparticipant_pattern_to_unit;
              eauto.
              erewrite Pattern.wf_actors; eauto.
              erewrite Choreography.wf_actors; eauto.
              eapply Choreography.wf_preservation; eauto.
            }
            {
              apply ProcessProofs.equal_implies_epsilon.
              eapply epp_not_in; eauto.
              eapply Choreography.wf_preservation; eauto.
            }
          }

      + (* D0 ∉ C1 *)
        assert (~ Actor.FSet.In D0 (Choreography.Label.actors l)).
        {
          rewrite step_label_subset; eauto.
        }
        contradiction.

    * (*let p = v@A in C2 -eps-> C2[v@A/p]*)
      inversion H8; subst; clear H8.
      inversion H6; subst; clear H6.
      Actor.simplify; subst; try contradiction.
      (* D0 = A *)
      Actor.Map.Tactics.compare_in_next; Actor.simplify.
      eexists; split; [ | reflexivity].
      apply Process.LetInB; auto.
      {
        rewrite epp_subst; auto.
        f_equiv.
        ChorEnv.simplify.
      }
      
    * contradict Hin. Actor.simplify.

    * contradict Hin. Actor.simplify.
    * (* epp *) Actor.simplify.
      compare_in_next; Actor.simplify.
      exfalso. apply (H D0).
      Actor.simplify.

    * Actor.simplify; subst; try contradiction.
      eexists; split; [ | reflexivity].
      rewrite H0. ChorEnv.simplify.
      constructor; auto.
    * edestruct IHHstep as [P1 [IH IH']]; eauto.
      exists (Process.Pair P1 (Process.epp D0 C2 s2)).
      split; [ | rewrite IH'; reflexivity ].
      apply Process.PairC1; auto.
      reflexivity.
    * edestruct IHHstep as [P2 [IH IH']]; eauto.
      exists (Process.Pair (Process.epp D0 C1 s1) P2).
      split; [ | rewrite IH'; reflexivity ].
      apply Process.PairC2; auto; try reflexivity.
      apply epp_value; auto.
    * eexists; split; [ | reflexivity].
      Actor.simplify; subst; try contradiction.
      + rewrite H0. ChorEnv.simplify.
        constructor; auto.
      + rewrite H0. ChorEnv.simplify.
        constructor; auto.
    * Actor.simplify; subst; try contradiction.
      + (* self-send *) exists (Process.Ret v).
        split; [ | reflexivity].
        constructor. reflexivity.
      + eexists. split; [ | reflexivity].
        constructor; auto.
      + eexists. split; [ | reflexivity].
        constructor; auto.
      + destruct Hin; subst; contradiction.
    * Actor.simplify; subst; try contradiction.
      + eexists. split; [ | reflexivity].
        constructor; Actor.simplify.
        inversion H0; subst; clear H0.
        constructor; auto. admit (* why is dim cfg > 0? *).
      + eexists. split; [ | reflexivity].
        apply Process.PairC2; auto; Actor.simplify.
        { constructor. }
        inversion H0; subst; clear H0.
        constructor; auto. Lia.lia.
      + destruct Hin; subst; contradiction.
    * Actor.simplify; subst; try contradiction.
      eexists. split; [ | reflexivity].
      constructor; auto; try reflexivity.
      rewrite H0. ChorEnv.simplify.

    * Actor.simplify;
        [ | Actor.Map.Tactics.compare_in_next ].
      + (* D0 = A *)
        eexists. split; [ | reflexivity].
        constructor; auto; try reflexivity.
        2:{rewrite H0. reflexivity. }
        destruct b; reflexivity.
      + (* D0 ∈ C1 ∪ C2 *)
        destruct Hin; subst; try contradiction.
        Actor.Map.Tactics.compare_in_next; try contradiction.
        eexists. split; [ | reflexivity].
        constructor.
        destruct b; reflexivity.
      + (* other *)
        exfalso.
        destruct Hin; subst; try contradiction.
        rewrite H0 in *. contradiction.
  Admitted.

(*
  Lemma step_epp_epsilon_step : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0 l0,
    (* do not support equiv steps or EPR self-send *)
    EPP.Label.epp D0 T ρ T' ρ' l = l0 ->
    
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
        eapply EPPProofs.Label.epp_nonempty_in; eauto.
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
            eapply Shape.Choreography.wf_preservation;
                eauto.
          }
          eapply let_in_C1'; eauto; try reflexivity.
          2:{
              apply EPPProofs.Process.project_nonparticipant_pattern_to_unit;
                eauto.
              erewrite Shape.Pattern.wf_actors;
                eauto.
              erewrite Shape.Choreography.wf_actors; eauto.
          }
          (* Must be the case that C1 -eps-> unit *)
          rewrite epsilon_step_right; eauto.
          apply ProcessProofs.equal_implies_epsilon.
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
      { eapply EPPProofs.Label.epp_nonempty_in; eauto.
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

    * eapply EpsilonStep.pair_C2; auto; try reflexivity.
      apply epp_value; auto.

    (** (* Because C1 is a value, [C1]_A = Ret v1 for a value v1. *) 
      rename H2 into HWF1, H4 into HWF2.
      apply epp_value with (B := D0) in HWF1; auto.
      destruct HWF1 as [v [Hv Hval]].
      eapply EpsilonStep.pair_C2; eauto.
      *)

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
          { unfold ChorEnv.epr in *.
            unfold Config.epr_cfg in *.
            inversion H0; subst; clear H0.
            admit (* well-formedness that says that Config.dim cfg > 0???*).
          }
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
          eapply Process.EPRB; auto.
          { inversion H0; Lia.lia. }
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
  Admitted.
*)

(*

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
*)


  Lemma step_epp_epsilon : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall D0, ~ Actor.FSet.In D0 (Choreography.Label.actors l) ->
    (* do not support equiv steps or EPR self-send *)
    
    Process.Epsilon
      (EPP.Process.epp D0 C s) 
      (EPP.Process.epp D0 C' s).
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep;
      intros s HWF D0 Hin; simpl in *;
      inversion HWF; subst; clear HWF.
    * Actor.Map.Tactics.compare_in_next.
      + (* D0 ∈ C1 *) 
        erewrite Pattern.wf_eq in *; eauto.
        rewrite IHHstep; auto.
        Actor.Map.Tactics.compare_in_next.
        - (* D0 ∈ C1' *)
          reflexivity.
        - (* D0 ∉ C1' *)
          (* C1' -eps-> unit *)
          eapply Process.let_in_unit_epsilon; auto.
          { apply Process.project_nonparticipant_pattern_to_unit; eauto.
            erewrite Pattern.wf_actors; eauto.
            rewrite Choreography.wf_actors; eauto.
            eapply Choreography.wf_preservation; eauto.
          }
          {
            apply ProcessProofs.equal_implies_epsilon.
            apply epp_not_in; eauto.
            eapply Choreography.wf_preservation; eauto.
          }
      + assert (~ Actor.FSet.In D0 (EPP.Choreography.actors C1')).
        { erewrite step_actors_subset; eauto. }
        Actor.Map.Tactics.compare_in_next; try contradiction.
        reflexivity.
    * Actor.Map.Tactics.compare_in_next; try contradiction.
      apply ProcessProofs.equal_implies_epsilon.
      {
        Actor.simplify.
        rewrite epp_subst; auto.
        ChorEnv.simplify.
        rewrite ProcessProofs.subst_Empty; try reflexivity.
        Var.simplify.
      }

    * inversion H8; subst; clear H8.
      inversion H6; subst; clear H6.
      repeat erewrite Pattern.wf_eq in *; eauto.
      
      Actor.Map.Tactics.compare_in_next.
      + (* D0 ∈ v1 ∪ v2 *) 
        repeat Actor.Map.Tactics.compare_in_next.
        - (* D0 ∈ v1 and v2 *)
          apply Process.epsilon_of_R.
          constructor.

        - (* D0 ∈ v1 *)
          etransitivity.
          { apply Process.epsilon_of_R. constructor. }
          f_equiv.
          eapply Process.let_in_unit_epsilon; auto.
          {
            apply Process.project_nonparticipant_pattern_to_unit; eauto.
            erewrite Pattern.wf_actors; eauto.
            rewrite Choreography.wf_actors; eauto.
          }
          {
            apply ProcessProofs.equal_implies_epsilon.
            apply epp_not_in; eauto.
          }

        - (* D0 ∈ v2 *)
          etransitivity.
          { apply Process.epsilon_of_R. constructor. }
          eapply Process.let_in_unit_epsilon; auto.
          {
            apply Process.project_nonparticipant_pattern_to_unit; eauto.
            erewrite Pattern.wf_actors; eauto.
            rewrite Choreography.wf_actors; eauto.
          }
          {
            apply ProcessProofs.equal_implies_epsilon.
            apply epp_not_in; eauto.
          }

        - exfalso. Actor.simplify.

      + (* D0 ∉ v1 ∪ v2 *)
        Actor.simplify.
        repeat Actor.Map.Tactics.compare_in_next;
          try contradiction.
        reflexivity.

    * inversion H4; subst; clear H4.
      Actor.Map.Tactics.compare_in_next; Actor.simplify.

    * Actor.Map.Tactics.compare_in_next; Actor.simplify.
      f_equiv.
      apply IHHstep; eauto.

    * Actor.simplify.

    * f_equiv.
      apply IHHstep; eauto.

    * f_equiv.
      apply IHHstep; eauto.
      
    * Actor.simplify.
    * Actor.simplify.
    * simpl. Actor.simplify.
    * simpl. Actor.simplify.
    * simpl. Actor.simplify.
      rewrite H0 in *.
      Actor.Map.Tactics.compare_in_next; try contradiction.
      assert (~ Actor.FSet.In D0 (Choreography.actors C1)).
      { Actor.simplify. }
      assert (~ Actor.FSet.In D0 (Choreography.actors C2)).
      { Actor.simplify. }

      apply ProcessProofs.equal_implies_epsilon.
      symmetry.
      destruct b; apply epp_not_in; auto.
  Qed.

          


  (* TODO: move to process.v *)
(*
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
            eapply Shape.Choreography.wf_preservation; eauto.
          }
          assert (~ Actor.FSet.In D0 (Choreography.Pattern.actors p)).
          {
            rewrite Shape.Pattern.wf_actors; eauto.
          }
          eapply Shape.Process.let_in_unit_epsilon.
          {
            eapply EPPProofs.Process.project_nonparticipant_pattern_to_unit;
              eauto.
          }
          {
            apply ProcessProofs.equal_implies_epsilon.
            apply epp_not_in; eauto.
            eapply Shape.Choreography.wf_preservation;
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
      eapply ProcessProofs.equal_implies_epsilon.
      erewrite epp_subst; eauto.
      ChorEnv.simplify.
      rewrite ProcessProofs.subst_Empty; auto.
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
        { eapply EPPProofs.Process.project_nonparticipant_pattern_to_unit;
            eauto.
        }
        {
          erewrite Shape.Pattern.wf_eq; eauto.
          apply ProcessProofs.equal_implies_epsilon.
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
        { eapply EPPProofs.Process.project_nonparticipant_pattern_to_unit;
            eauto.
        }
        {
          erewrite Shape.Pattern.wf_eq; eauto.
          apply ProcessProofs.equal_implies_epsilon.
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
      apply ProcessProofs.equal_implies_epsilon.
      destruct b.
      + (* D0 ∉ C1 *) 
        erewrite epp_not_in; eauto; try reflexivity.
        Actor.simplify.
      + (* D0 ∉ C2 *) 
        erewrite epp_not_in; eauto; try reflexivity.
        Actor.simplify.
  Qed.
*)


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

Definition update_on (X : Actor.FSet.t) (f : Actor.t -> Process.t) N :=
  Actor.FSet.fold (fun tgt N' => Actor.Map.add tgt (f tgt) N') X N.
Definition update_on_epp (X : Actor.FSet.t) C' s N :=
  update_on X (fun A => EPP.Process.epp A C' s) N.
  
Lemma update_on_find : forall X A f N,
  Actor.Map.find A (update_on X f N) = 
    if Actor.Map.FSetProofs.in_dec A X
    then Some (f A)
    else Actor.Map.find A N.
Proof.
  intros.
  rewrite in_dec_elements.
  unfold update_on.
  rewrite Actor.FSet.fold_1.
  remember (Actor.FSet.elements X) as ls eqn:Hls.
  clear X Hls.
  revert N f A.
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
Lemma update_on_MapsTo : forall A P X f N,
  Actor.Map.MapsTo A P (update_on X f N)
  <->
  (Actor.FSet.In A X /\ P = f A)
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

(*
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
Qed.
*)

Lemma step_epsilon_inversion : forall P P',
  Process.step P Process.Label.Epsilon P' ->
  Process.Epsilon P P'.
Proof.
  intros.
  dependent induction H; auto.
  * rewrite IHstep; auto.
    apply ProcessProofs.equal_implies_epsilon.
    f_equiv; auto.
  * apply Process.Cong.CBase; auto.
  * rewrite IHstep; auto.
    apply ProcessProofs.equal_implies_epsilon.
    f_equiv; auto.
  * rewrite IHstep; auto.
    apply ProcessProofs.equal_implies_epsilon.
    f_equiv; auto.
Qed.

Lemma EPP_N_mapsto :
  forall C s, Choreography.WellFormed C s ->
  forall N X,
    (forall D, Actor.FSet.In D X -> Actor.Map.In D N) ->
    forall D, Actor.FSet.In D X ->
    Actor.Map.MapsTo D (Process.epp D C s) N.
Admitted.

Lemma step_send_inversion : forall C refs cfg A e B C' refs' cfg',
  Choreography.step C refs cfg
    (Choreography.Label.Send A e B) C'
    refs' cfg' ->
  Expr.Val e /\ ChorEnv.Equal refs' refs /\ cfg' = cfg.
Admitted.

Lemma step_epr_inversion : forall C refs cfg A B C' refs' cfg',
  Choreography.step C refs cfg
    (Choreography.Label.EPR A B) C'
    refs' cfg' ->
  exists qA qB refs0,
    A <> B /\ ChorEnv.epr A B refs cfg = (qA, qB, refs0, cfg') /\ ChorEnv.Equal refs' refs0.
Admitted.

Lemma step_loc_inversion : forall C refs cfg A C' refs' cfg',
  Choreography.step C refs cfg
    (Choreography.Label.Loc A) C'
    refs' cfg' ->
  ChorEnv.Equal refs' (Actor.Map.add A (refs' !! A) refs).
Admitted.

Lemma step_if_inversion : forall C refs cfg A b tgts C' refs' cfg',
  Choreography.step C refs cfg
    (Choreography.Label.If A b tgts) C'
    refs' cfg' ->
  ~ Actor.FSet.In A tgts /\ ChorEnv.Equal refs' refs /\ cfg' = cfg.
Admitted.



Theorem soundness : forall l C C' refs cfg refs' cfg',
    Choreography.step C refs cfg l C' refs' cfg' ->
    forall s, Shape.Choreography.WellFormed C s ->
    forall N N',
      (forall D, Actor.FSet.In D (Choreography.Label.actors l) -> Actor.Map.In D N) ->
      (forall D, Actor.FSet.In D (Choreography.Label.actors l) -> Actor.Map.In D N') ->
      EPP.Network.EPP_N s C N -> (* assume N = [C] *)
      EPP.Network.EPP_N s C' N' -> (* assume N = [C] *)

    (*network_EpsilonStep N refs cfg l N' refs' cfg'.*)
    exists N0, Network.step N refs cfg l N0 refs' cfg'
              /\ network_epsilon N0 N'.
                (* [C] -l-> N0 -eps-> [C'] *)
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  intros s HWF N N' HWF_N HWF_N' HEPP_N HEPP_N'.
  
  rewrite Proofs.EPP_N_spec in HEPP_N, HEPP_N'.

  (*
  intros D0 P P' HP HP'.
  (*rewrite update_on_MapsTo in HP'.*)
  unfold EpsilonStep.label_relation.
  *)

  destruct l as [A e B | A B | A | | A b tgts ];
    simpl.

  * (* Send *)
    edestruct EpsilonStep.step_epp_step with (D0 := A)
      as [PA [HstepA HepsA]];
      eauto; simpl; Actor.simplify.
    edestruct EpsilonStep.step_epp_step with (D0 := B)
      as [PB [HstepB HepsB]];
      eauto; simpl; Actor.simplify.
    Actor.Map.Tactics.compare A B.
    { (* self-send *)
      simpl in *. Actor.simplify.
      apply step_epsilon_inversion in HstepA.
      exists N'. split.
      2:{ intros A0 P1 P2 H1 H2. 
        apply HEPP_N' in H1.
        apply HEPP_N' in H2.
        apply ProcessProofs.equal_implies_epsilon.
        rewrite H1, <- H2. reflexivity.
      }
      admit (* N shouldn't step via Send A e A here; it should step via Loc A...*).
    }
    simpl in *. Actor.simplify.
    exists (Actor.Map.add A PA (Actor.Map.add B PB N)).
    edestruct step_send_inversion
      as [Hval [Hrefs ?]]; eauto; subst.
    split.
    + econstructor; eauto; try reflexivity.
      { eapply EPP_N_mapsto; eauto; Actor.simplify. }
      { eapply EPP_N_mapsto; eauto; Actor.simplify. }

    + intros D PDA PDB HA HB.
      Actor.simplify.
      destruct HA as [[? ?] | [? HA]]; subst; auto.
      {
        rewrite HepsA.
        apply ProcessProofs.equal_implies_epsilon.
        apply HEPP_N' in HB. subst; reflexivity.
      }
      destruct HA as [[? ?] | [? HA]]; subst.
      {
        rewrite HepsB.
        apply ProcessProofs.equal_implies_epsilon.
        apply HEPP_N' in HB.
        subst; reflexivity.
      }
      {
        apply HEPP_N in HA.
        apply HEPP_N' in HB.
        subst.
        eapply EpsilonStep.step_epp_epsilon; eauto.
        { simpl; Actor.simplify. }
      }

  * (* EPR *)
    edestruct EpsilonStep.step_epp_step with (D0 := A)
      as [PA [HstepA HepsA]];
      eauto; simpl; Actor.simplify.
    edestruct EpsilonStep.step_epp_step with (D0 := B)
      as [PB [HstepB HepsB]];
      eauto; simpl; Actor.simplify.
    exists (Actor.Map.add A PA (Actor.Map.add B PB N)).
    edestruct step_epr_inversion
      as [qA [qB [refs0 [? [Hepr Hrefs]]]]]; eauto.
    split.
    2:{
      intros D0 P1 P2 H1 H2.
      Actor.simplify.
      destruct H1 as [[? ?] | [? H1]]; subst.
      { rewrite HepsA. apply HEPP_N' in H2; subst. reflexivity. }
      destruct H1 as [[? ?] | [? H1]]; subst.
      { rewrite HepsB. apply HEPP_N' in H2; subst. reflexivity. }
      { apply HEPP_N in H1. apply HEPP_N' in H2. subst.
        eapply EpsilonStep.step_epp_epsilon; eauto.
        { simpl; Actor.simplify. }
      }
    }

    simpl in *. Actor.simplify.
    econstructor; eauto; try reflexivity.
    { eapply EPP_N_mapsto; eauto; simpl; Actor.simplify. }
    { eapply EPP_N_mapsto; eauto; simpl; Actor.simplify. }
    { inversion Hepr; subst; auto. }
    { inversion Hepr; subst; auto. }

  * (* Loc *)
    edestruct EpsilonStep.step_epp_step with (D0 := A)
      as [PA [HstepA HepsA]];
      eauto; simpl; Actor.simplify.
    simpl in *. Actor.simplify.
    exists (Actor.Map.add A PA N).
    split.
    2:{
      admit (* true *).
    }
    econstructor; eauto; try reflexivity.
    { eapply EPP_N_mapsto; eauto; simpl; Actor.simplify. }
    { eapply step_loc_inversion; eauto. }

  * (* Epsilon *)
    exists N.
    split.
    {
      admit (* TODO: add an epsilon step to Network.step *).
    }
    {
      intros D P1 P2 H1 H2.
      apply HEPP_N in H1.
      apply HEPP_N' in H2.
      subst.
      eapply EpsilonStep.step_epp_epsilon; eauto.
      { simpl. Actor.simplify. }
    }

  * (* If *)
    edestruct EpsilonStep.step_epp_step with (D0 := A)
      as [PA [HstepA HepsA]];
      eauto; simpl; Actor.simplify.
    simpl in *; Actor.simplify.
    edestruct step_if_inversion as [? [Hrefs ?]]; eauto; subst.

    (* What exactly should the network be? *)
    (* needs to be a non-Prop type to destruct things okay. *)
    assert (Hdestruct : forall D, Actor.FSet.In D tgts ->
      exists PD, Process.step (Process.epp D C s) (Process.Label.ReceiveIf b A) PD /\ Process.Epsilon PD (Process.epp D C' s)).
    { intros.
      edestruct EpsilonStep.step_epp_step with (D0 := D)
      as [PD [HstepD HepsD]];
      eauto; simpl; Actor.simplify.
      simpl in *. Actor.simplify.
      destruct (Actor.Map.FSetProofs.in_dec D tgts) as [Hin | Hin];
        try contradiction.
      exists PD; split; auto.
    }
    assert (f : Actor.t -> Process.t). admit. (* TODO *)
    assert (Hf_spec : forall D0,
      Actor.FSet.In D0 tgts ->
      Process.step (Process.epp D0 C s) (Process.Label.ReceiveIf b A) (f D0)
      /\
      Process.Epsilon (f D0) (Process.epp D0 C' s)
      ).
    admit.
    exists (update_on tgts f (Actor.Map.add A PA N)).
    split.
    2:{
      intros D0 P1 P2 H1 H2.
      rewrite update_on_MapsTo in H1.
      apply HEPP_N' in H2; subst.
      destruct H1 as [[H1 ?] | [Hin H1]]; subst.
      { edestruct Hf_spec; eauto. }
      Actor.simplify.
      destruct H1 as [[? ?] | [? H1]]; subst; auto.
      
      apply HEPP_N in H1; subst.
      eapply EpsilonStep.step_epp_epsilon; eauto.
      simpl. Actor.simplify.
    }
    econstructor; eauto.
    { eapply EPP_N_mapsto; eauto; simpl; Actor.simplify. }
    { 
      rewrite update_on_MapsTo.
      right. split; Actor.simplify.
    }
    {
      intros B HB.
      exists (Process.epp B C s).
      exists (f B).
      split.
      { eapply EPP_N_mapsto; eauto; simpl; Actor.simplify. }
      split.
      2:{ rewrite update_on_MapsTo. left. auto. }
      edestruct Hf_spec; eauto.
    }
    {
      intros B ? HB.
      rewrite update_on_find.
      Actor.Map.Tactics.compare_in_next; try contradiction.
      Actor.simplify.
    }
  
Admitted.
