From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Network EPP Proofs.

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


Lemma subst_local : forall C A σ,
  Network.Process.Equiv
    (EPP.Process.epp A (Choreography.subst σ C))
  (* Note, since SendIf has an FSet of actors in it, equality must be replaced by something that respects equivalence of actor sets *)
    (Network.Process.subst (σ!!A) (EPP.Process.epp A C)).
Proof.
  induction C; intros; simpl; auto.
  * rewrite IHC1; rewrite IHC2.
    apply Network.Process.LetInEquivProper; auto; try reflexivity.
    rewrite <- Network.Process.substProper; auto. reflexivity.
    rewrite remove_domain_eq.
    reflexivity.
      
  * Actor.simplify.
  * reflexivity.
  * rewrite IHC1, IHC2; reflexivity.
  * Actor.simplify.
  * Actor.simplify.
  * 
    rename t into B.
    simpl.
    Actor.simplify.
    { (* A = B *)
      rewrite IHC1, IHC2.
      simpl.
      repeat rewrite actors_subst_eq.
      reflexivity.
    }
    repeat match goal with
    | [ |- context[Actor.Map.FSetProofs.in_dec ?A ?X ]]  =>
      destruct (Actor.Map.FSetProofs.in_dec A X) as [? | ?]
    end; Actor.simplify.
    {
      simpl. 
      rewrite IHC1, IHC2.
      reflexivity.
    }
    {
      exfalso.
      apply n.
      repeat rewrite actors_subst_eq in H.
      destruct H; auto.
    }
    {
      exfalso.
      apply n.
      repeat rewrite actors_subst_eq.
      destruct H; auto.
    }
Qed.



Fixpoint unit_pattern (T : Choreography.Typ.t) : Expr.Pattern.t :=
  match T with
  | Choreography.Typ.Local _ _ | Choreography.Typ.Unit => 
    Expr.Pattern.Unit
  | Choreography.Typ.Tensor T1 T2 =>
    Expr.Pattern.Pair (unit_pattern T1) (unit_pattern T2)
  end.

Fixpoint unit_process (T : Choreography.Typ.t) : Network.Process.t :=
  match T with
  | Choreography.Typ.Local _ _ | Choreography.Typ.Unit => 
    Network.Process.Ret Expr.Unit
  | Choreography.Typ.Tensor T1 T2 =>
    Network.Process.Pair (unit_process T1) (unit_process T2)
  end.

Lemma epp_unit_pattern : forall G D p τ A,
  Choreography.Pattern.WellTyped G D p τ ->
  ~ Actor.FSet.In A (Choreography.Pattern.actors p) ->
  EPP.Pattern.epp A p = unit_pattern τ.
Proof.
  intros ? ? ? ? ? HWT.
  induction HWT; intros Hin; simpl in *; auto.
  * Actor.simplify.
  * Actor.simplify.
    rewrite IHHWT1, IHHWT2; auto.
Qed.


Lemma LetIn_unit_equiv : forall T P,
  Network.Process.Equiv
    (Network.Process.LetIn (unit_pattern T) (unit_process T) P)
    P.
Proof.
  induction T; intros P; simpl.
  * repeat constructor.
  * repeat constructor.
  * rewrite <- (IHT1 P) at 2.
    rewrite <- (IHT2 P) at 2.
    repeat constructor.
Qed.

Lemma epp_unit_process : forall G D T C τ A,
  Choreography.WellTyped G D T C τ ->
  ~ Actor.FSet.In A (Choreography.actors C) ->
  Network.Process.Equiv
    (EPP.Process.epp A C)
    (unit_process τ).
Proof.
  intros ? ? ? ? ? ? HWT.
  induction HWT; simpl; intros Hin; auto.
  * simpl in *. Actor.simplify.
    inversion H; subst; clear H.
    erewrite epp_unit_pattern; eauto.
    rewrite IHHWT1; auto.
    rewrite LetIn_unit_equiv; auto.

  * Actor.simplify.
  * reflexivity.
  * Actor.simplify. 
    rewrite IHHWT1, IHHWT2; auto.
    reflexivity.
  * Actor.simplify.
  * Actor.simplify.
  * Actor.simplify.

    repeat match goal with
    | [ |- context[Actor.Map.FSetProofs.in_dec ?A ?X ]]  =>
      destruct (Actor.Map.FSetProofs.in_dec A X) as [? | ?]
    end; Actor.simplify.
Qed.

Lemma epsilon_step_sound : forall C T ρ C' T' ρ' A,
  Choreography.step C T ρ
    Choreography.Label.Epsilon
    C' T' ρ' ->
  Network.Process.Equiv
    (EPP.Process.epp A C)
    (EPP.Process.epp A C').
Proof.
  intros.
  dependent induction H; subst; simpl in *.
  * rewrite IHstep; auto. reflexivity.
  * repeat constructor.
  * repeat constructor.
  * rewrite IHstep; auto.
    reflexivity.
  * rewrite IHstep; auto. reflexivity.
  * rewrite IHstep; auto. reflexivity.
Qed.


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


Definition equiv_step P1 l P2 : Prop :=
  exists P1' P2',
    Network.Process.step P1' l P2' /\
    Network.Process.Equiv P1 P1' /\
    Network.Process.Equiv P2 P2'.

Lemma step_equiv_step : forall P1 l P2,
  Network.Process.step P1 l P2 ->
  equiv_step P1 l P2.
Proof.
  intros. exists P1, P2.
  repeat split; auto; reflexivity.
Qed.

#[global] Instance equiv_step_Proper :
  Proper
  (Network.Process.Equiv ==> eq ==> Network.Process.Equiv ==> iff)
  equiv_step.
Proof.
  intros ? ? H ? ? ? ? ? H'; subst.
  split; intros [? [? [? [? ?]]]].
  * eexists. eexists. split; eauto.
    rewrite <- H, <- H'. auto.
  * eexists. eexists. split; eauto.
    rewrite H, H'. auto.
Qed.


Lemma value_ret_value : forall V,
  Choreography.Val V ->
  forall B, exists v, 
    Network.Process.Equiv
      (EPP.Process.epp B V)
      (Network.Process.Ret v)
    /\ Expr.Val v.
Proof.
  intros V HV.
  induction HV; intros B; simpl.
  * Actor.simplify.
    { eexists; split; eauto. reflexivity. }
    { eexists; split. reflexivity. constructor. }
  * eexists; split. reflexivity. constructor.
  * destruct (IHHV1 B) as [v1' [IHV1 ?]].
    destruct (IHHV2 B) as [v2' [IHV2 ?]].
    exists (Expr.Pair v1' v2').
    split.
    { rewrite IHV1, IHV2. constructor. constructor. }
    { constructor; auto. }
Qed.


(* Need something slightly stronger: [C]_A steps to something equivalent to [C']_A. *)
Lemma local_step_sound_eq :forall C T ρ A C' T' ρ',
  Choreography.step C T ρ
    (Choreography.Label.Loc A)
    C' T' ρ' ->
  forall G D T0 τ, Choreography.WellTyped G D T0 C τ ->
  equiv_step
    (EPP.Process.epp A C)
    (Network.Label.Internal (T!!A) ρ (T'!!A) ρ')
    (EPP.Process.epp A C').
Proof.
  intros ? ? ? ? ? ? ? H.
  dependent induction H; intros ? ? ? ? HWT; simpl in *.

  * inversion HWT; subst; clear HWT.
    edestruct (IHstep A) as [P1 [P2 [IH [IH1 IH2]]]]; eauto.
    rewrite IH1. rewrite IH2.
    apply step_equiv_step.
    constructor; auto.

  * Actor.simplify.
    rewrite subst_local. autorewrite with var_db. Actor.simplify.
    apply step_equiv_step.
    apply Network.Process.LetInB; auto.

  * (* We know that A∉Actors(C1) therefore it should be the case
       that [[C1]]_A == ()??
       *)
    inversion HWT; subst; clear HWT.
    inversion H5; subst; clear H5.
    rewrite epp_unit_process with (C := C1); eauto.
    2:{ specialize (H0 A). Actor.simplify. }
    erewrite epp_unit_pattern; eauto.
    2:{ admit (* true *). }
    repeat rewrite LetIn_unit_equiv.
    eapply IHstep; eauto.
    
  * Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
    rewrite H0. ChorEnv.simplify.

  * inversion HWT; subst; clear HWT.
    edestruct (IHstep A) as [P1 [P1' [IH [IH1 IH1']]]]; eauto.
    rewrite IH1. rewrite IH1'.
    apply step_equiv_step.
    constructor; auto.

  * (* Because C1 is a value, [C1]_A = Ret v1 for a value v1. *) 
    apply value_ret_value with (B := A) in H.
    destruct H as [v [Hv Hval]].
    rewrite Hv.

    inversion HWT; subst; clear HWT.
    edestruct (IHstep A) as [P2 [P2' [IH [IH2 IH2']]]]; eauto.
    rewrite IH2. rewrite IH2'.
    apply step_equiv_step.
    constructor; auto.


  * Actor.simplify.
    + (* A = B *) 
      apply step_equiv_step.
      constructor. rewrite H0.
      autorewrite with var_db. Actor.simplify.
    + (* A <> B *)
      apply step_equiv_step.
      constructor. rewrite H0.
      autorewrite with var_db. Actor.simplify.
  * Actor.simplify.
    apply step_equiv_step.
    constructor; eauto.
    { rewrite H0. autorewrite with var_db. Actor.simplify. }
Admitted.


Lemma local_step_sound_neq : forall C T ρ C' T' ρ' A,
  Choreography.step C T ρ
    Choreography.Label.Epsilon
    C' T' ρ' ->
  Network.Process.Equiv
    (EPP.Process.epp A C)
    (EPP.Process.epp A C').
Proof.
  intros ? ? ? ? ? ? ? H.
  dependent induction H; subst; simpl.
  * rewrite IHstep; auto. reflexivity.
  * constructor. constructor.
  * constructor. constructor.
  * rewrite IHstep; auto. reflexivity.
  * rewrite IHstep; auto. reflexivity.
  * rewrite IHstep; auto. reflexivity.
Qed.   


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
      + simpl. Search Var.FSet.In Var.FSet.empty.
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


Lemma actors_subst : forall C σ,
    Choreography.actors (Choreography.subst σ C)
    = Choreography.actors C.
Proof.
    induction C; intros σ; simpl; auto;
      try rewrite IHC1;
      try rewrite IHC2;
      auto.
Qed.

Lemma epp_subst : forall C B σ,
    EPP.Process.epp B (Choreography.subst σ C)
    = Network.Process.subst (ChorEnv.find B σ) (EPP.Process.epp B C).
Proof.
    induction C; intros B σ; simpl; auto;
        try (repeat Actor.Map.Tactics.reduce_eq_dec;
             subst; auto; fail).
    * (* LetIn *)
      rewrite IHC1, IHC2.
      rename t into p.
      f_equal.
      apply Network.Process.substProper; auto.
      admit (* true -- lemma *).

    * rewrite IHC1, IHC2.
      auto.

    * rewrite IHC1, IHC2.
      repeat Actor.Map.Tactics.reduce_eq_dec;
        simpl; auto;
        repeat rewrite actors_subst;
        Actor.simplify.
      match goal with
      | [ |- context[Actor.Map.FSetProofs.in_dec ?A ?X]] =>
        destruct (Actor.Map.FSetProofs.in_dec A X)
          as [Hin | Hin]
      end; auto.
Admitted.

Lemma epp_val : forall A C,
    Choreography.Val C ->
    Network.Process.Val (EPP.Process.epp A C).
Proof.
    intros ? C HC.
    induction HC; simpl;
      try repeat constructor; auto.
    Actor.simplify; repeat constructor; auto.
Qed.


Lemma soundness_local : forall C A refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Label.Loc A) C' refs' cfg' ->
    Network.Process.step (EPP.Process.epp A C) (Network.Label.Internal (refs!!A) cfg (refs'!!A) cfg') (EPP.Process.epp A C').
Proof.
    intros ? ? ? ? ? ? ? Hstep.
    dependent induction Hstep; simpl.
    * constructor; auto.
    * Actor.simplify.
      rewrite epp_subst. Actor.simplify.
      apply Network.Process.LetInB; simpl; auto.
      ChorEnv.simplify.


    * (* DELAY *)
      Actor.simplify.
      (* A ∉ actors p  ==> Pattern.epp A p = unit-ish *)
      (* Doesn't actually step to the thing, but is equivalent to the thing. *)
      admit.
    * Actor.simplify.
      rewrite H0. ChorEnv.simplify.
      constructor; auto.
    * apply Network.Process.PairC1; auto.
    *
      apply value_ret_value with (B := A) in H.
      destruct H as [v [Hequiv Hval]].
      (*rewrite Hequiv.*) admit.

    * rewrite H0. ChorEnv.simplify; subst.
      { constructor; auto. }
      { constructor; auto. }
    * Actor.simplify.
      rewrite H0.
      ChorEnv.simplify.
      constructor; auto.
Admitted.

Lemma soundness_send : forall C A e B refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    A <> B ->
    Network.Process.step (EPP.Process.epp A C) (Network.Label.Send e B) (EPP.Process.epp A C').
Proof.
  intros ? ? ? ? ? ? ? ? ? Hstep ?.
  dependent induction Hstep; simpl.
  * apply Network.Process.LetInC; auto.
  * admit (* delay rule *).
  * apply Network.Process.PairC1; auto.
  * admit (* apply Network.Process.PairC2; auto.*).
  * Actor.Map.Tactics.reduce_eq_dec. 
    Actor.Map.Tactics.reduce_eq_dec.
    apply Network.Process.SendB; auto.
Admitted.

Lemma soundness_receive : forall C A e B refs cfg C' refs' cfg',
    A <> B ->
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    Network.Process.step (EPP.Process.epp B C) (Network.Label.Receive A e) (EPP.Process.epp B C').
Proof.
  intros ? ? ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep; simpl.
  * apply Network.Process.LetInC; auto.
  * admit (* delay rule *).
  * apply Network.Process.PairC1; auto.
  * admit. (*apply Network.Process.PairC2; auto.*)

  * Actor.simplify. 
    apply Network.Process.ReceiveB; auto.
Admitted.  

(* 
LetIn Pattern.Unit Unit Unit takes an Epsilon step to Unit, but its projection changes from Process.LetIn to Process.Unit at every actor. Since Epsilon has no actors, this admitted equality equates distinct constructors and allows deriving False. Replace it with equivalence modulo administrative reductions and update its consumers; the same false equality appears in src/Network/Completeness.v.*)
Lemma epp_not_in_eq : forall C refs cfg l C' refs' cfg' A,
  Choreography.step C refs cfg l C' refs' cfg' ->
  ~ Actor.FSet.In A (Choreography.Label.actors l) ->
  EPP.Process.epp A C' = EPP.Process.epp A C.
Admitted.


Theorem soundness : forall l C C' refs cfg refs' cfg',
    Choreography.step C refs cfg l C' refs' cfg' ->
    forall N,
      (forall D, Actor.FSet.In D (Choreography.Label.actors l) -> Actor.Map.In D N) ->
      EPP.Network.EPP_N C N ->
    exists N', Network.Network.step N refs cfg l N' refs' cfg'
              /\ EPP.Network.EPP_N C'  N'.
Proof.
  destruct l as [A e B | | | | ]; intros.
  * (* Send *)
    Actor.Map.Tactics.compare A B.
    { (* self-send *) admit. }
    exists (Actor.Map.add A (EPP.Process.epp A C') (Actor.Map.add B (EPP.Process.epp B C') N)).
    split.
    2:{
      apply Proofs.EPP_N_spec.
      intros D PD HD.
      Actor.simplify.
      destruct HD as [[? ?] | HD]; subst; auto.
      destruct HD as [? [[? ?] | [? HD]]]; subst; auto.
      erewrite epp_not_in_eq; eauto.
      2:{ simpl. Actor.simplify. }
      rewrite Network.Proofs.EPP_N_spec in H1.
      apply H1; auto.
    }
    eapply Network.Network.Send; auto.
    4:{ eapply soundness_send; eauto. }
    4:{ eapply soundness_receive; eauto. }
    4:{ reflexivity. }
    admit.
    admit.
    admit.
    admit.
    admit.

  * admit.
  * admit.
  * admit.
  * admit. 

Admitted.