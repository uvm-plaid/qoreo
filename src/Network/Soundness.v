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
  Network.Process.Equal
    (EPP.Process.epp A (Choreography.subst σ C))
  (* Note, since SendIf has an FSet of actors in it, equality must be replaced by something that respects equivalence of actor sets *)
    (Network.Process.subst (σ!!A) (EPP.Process.epp A C)).
Proof.
  induction C; intros; simpl; auto.
  * rewrite IHC1; rewrite IHC2.
    apply Network.Process.CLetIn; try reflexivity.
    f_equiv.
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

Lemma EquivStep : forall P1 P2,
  Network.Process.EquivR P1 P2 ->
  Network.Process.Equiv P1 P2.
Proof.
  intros.
  eapply Network.Process.BaseCong; eauto.
  reflexivity.
  reflexivity.
Qed.

Lemma LetIn_unit_equiv : forall T P,
  Network.Process.Equiv
    (Network.Process.LetIn (unit_pattern T) (unit_process T) P)
    P.
Proof.
  induction T; intros P; simpl.
  * apply EquivStep. constructor.
  * apply EquivStep. constructor.
  * rewrite <- (IHT1 P) at 2.
    rewrite <- (IHT2 P) at 2.
    apply EquivStep. constructor.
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
  * apply EquivStep. constructor.
  * apply EquivStep. constructor.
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
    Network.Process.Equiv P1 P1' /\
    Network.Process.step P1' l P2' /\
    Network.Process.Equiv P2 P2'.

Lemma step_equiv_step : forall P1 l P2,
  Network.Process.step P1 l P2 ->
  equiv_step P1 l P2.
Proof.
  intros. exists P1, P2.
  repeat split; auto; reflexivity.
Qed.

Lemma equiv_step_Proper' : forall P1 P1' l1 P2 P2' l2,
  Network.Process.Equiv P1 P1' ->
  equiv_step P1' l1 P2' ->
  Network.Process.Equiv P2 P2' ->
  Network.Label.Equiv l1 l2 ->
  equiv_step P1 l2 P2.
Proof.
  intros ? ? ? ? ? ? H1 Hstep H2 Hl.
  destruct Hstep as [P1'' [P2'' [H1' [Hstep H2']]]].
  exists P1'', P2''.
  repeat split.
  * rewrite H1. auto.
  * rewrite <- Hl. auto.
  * rewrite H2. auto.
Qed.

(*
#[global] Instance equiv_step_Proper :
  Proper
  (Network.Process.Equiv ==> Network.Label.Equiv ==> Network.Process.Equiv ==> IFF)
  equiv_step.
Proof.
  intros ? ? H ? ? Hl ? ? H'; subst.
  split; intros [? [? [? [? ?]]]].
  * eexists. eexists. repeat split.
    { rewrite <- H. eauto. }
    { rewrite <- Hl. eauto. }
    { rewrite <- H'. eauto. }

  * eexists. eexists. repeat split.
    { rewrite H. eauto. }
    { rewrite Hl. eauto. }
    { rewrite H'. eauto. }
Qed.
*)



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
    { rewrite IHV1, IHV2. apply EquivStep. constructor. }
    { constructor; auto. }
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


Lemma Equal_Equiv : forall P1 P2,
  Network.Process.Equal P1 P2 ->
  Network.Process.Equiv P1 P2.
Admitted.

Lemma equiv_step_LetInC1 : forall p P1 P2 l l' p' P1' P2',
    equiv_step P1 l P1' ->
    Network.Process.Equal P2 P2' ->
    Network.Label.Equiv l l' ->
    p = p' ->
    equiv_step (Network.Process.LetIn p P1 P2)
                l'
                (Network.Process.LetIn p' P1' P2').
Proof.
  intros p P1 P2 l l' p' P1' P2' Hstep HP2 Hl ?; subst.
  destruct Hstep as [P0 [P0' [H0 [Hstep0 H0']]]].
  (* P1 ->eps P0 -l-> P0' ->eps P1' *)
  exists (Network.Process.LetIn p' P0 P2).
  exists (Network.Process.LetIn p' P0' P2).
  rewrite <- Hl; clear l' Hl.
  rewrite H0; clear P1 H0.

  repeat split.
  * reflexivity.
  * apply Network.Process.LetInC; auto.
    reflexivity.
  * symmetry in HP2.
    apply Equal_Equiv in HP2.
    rewrite H0', HP2.
    reflexivity.
Qed.


Lemma equiv_step_LetInC2 : forall p P1 P2 l P1' P2' tau,
    equiv_step P2 l P2' ->
    Network.Process.Equiv P1 (unit_process tau) ->
    Network.Process.Equiv P1' (unit_process tau) ->
    p = unit_pattern tau ->
    equiv_step (Network.Process.LetIn p P1 P2)
                l
                (Network.Process.LetIn p P1' P2').
Proof.
  intros p P1 P2 l P1' P2' tau Hstep H1 H1' Hp; subst.
  destruct Hstep as [P0 [P0' [H0 [Hstep0 H0']]]].
  
  exists P0.
  exists P0'.

  repeat split; auto.
  * rewrite H1. rewrite LetIn_unit_equiv. auto.
  * rewrite H1'. rewrite LetIn_unit_equiv. auto.
Qed.


Lemma equiv_step_PairC1 : forall P1 P2 l P1' P2',
    equiv_step P1 l P1' ->
    Network.Process.Equal P2 P2' ->
    equiv_step (Network.Process.Pair P1 P2)
                l
                (Network.Process.Pair P1' P2').
Proof.
  intros P1 P2 l P1' P2' Hstep HP2.
  destruct Hstep as [P0 [P0' [H0 [Hstep0 H0']]]].
  (* P1 ->eps P0 -l-> P0' ->eps P1' *)
  exists (Network.Process.Pair P0 P2).
  exists (Network.Process.Pair P0' P2).
  rewrite H0; clear P1 H0.

  repeat split.
  * reflexivity.
  * apply Network.Process.PairC1; auto.
    reflexivity.
  * symmetry in HP2.
    apply Equal_Equiv in HP2.
    rewrite H0', HP2.
    reflexivity.
Qed.


Lemma equiv_step_PairC2 : forall P1 P2 l P1' P2' v,
    equiv_step P2 l P2' ->
    Expr.Val v ->
    Network.Process.Equiv P1 (Network.Process.Ret v) ->
    Network.Process.Equiv P1' (Network.Process.Ret v) ->
    equiv_step (Network.Process.Pair P1 P2)
                l
                (Network.Process.Pair P1' P2').
Proof.
  intros P1 P2 l P1' P2' v Hstep Hv HP1 HP2.
  destruct Hstep as [P0 [P0' [H0 [Hstep0 H0']]]].
  
  exists (Network.Process.Pair (Network.Process.Ret v) P0).
  exists (Network.Process.Pair (Network.Process.Ret v) P0').

  repeat split.
  * rewrite HP1. rewrite H0. reflexivity.
  * apply Network.Process.PairC2; auto.
  * rewrite H0'. rewrite HP2. reflexivity.
Qed. 
 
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
    assert (IH : equiv_step (EPP.Process.epp A C1)
                    (Network.Label.Internal (T!!A) cfg (T'!!A) cfg')
                    (EPP.Process.epp A C1')).
    { eapply IHstep; eauto. }
    eapply equiv_step_LetInC1; eauto;
      try reflexivity.

  * Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
    rewrite subst_local.
    autorewrite with var_db.
    Actor.simplify.

  * (* We know that A∉Actors(C1) therefore it should be the case
       that [[C1]]_A == ()??
       *)
    inversion HWT; subst; clear HWT.
    inversion H5; subst; clear H5.
    assert (Hdisj : ~ Actor.FSet.In A (Choreography.Choreography.actors C1)).
    { intros Hin. apply (H0 A). Actor.simplify. }

    (* epp A C1 -eps-> () *)
    assert (HC1 : Network.Process.Equiv (EPP.Process.epp A C1) (unit_process tau)).
    {
      eapply epp_unit_process; eauto.
    }
    erewrite epp_unit_pattern; eauto.
    2:{
      erewrite <- in_typ_in_pat_iff; eauto.
      intros Hin.
      eapply in_typ_in_chor in Hin; eauto.
    }
    eapply equiv_step_Proper'
      with (P1' := EPP.Process.epp A C2)
           (P2' := EPP.Process.epp A C2');
      eauto;
      try reflexivity.
    {
      rewrite HC1.
      apply LetIn_unit_equiv.
    }
    {
      rewrite HC1.
      apply LetIn_unit_equiv.
    }
    
  * Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
    rewrite H0. ChorEnv.simplify.

  * inversion HWT; subst; clear HWT.
    apply equiv_step_PairC1; try reflexivity.
    eapply IHstep; eauto.

  * (* Because C1 is a value, [C1]_A = Ret v1 for a value v1. *) 
    inversion HWT; subst; clear HWT.
    apply value_ret_value with (B := A) in H.
    destruct H as [v [Hv Hval]].
    eapply equiv_step_PairC2; eauto.


  * Actor.simplify.
    + (* A = B *) 
      apply step_equiv_step.
      constructor. rewrite H0.
      autorewrite with var_db. Actor.simplify.
    + (* A <> B *)
      apply step_equiv_step.
      constructor; auto. rewrite H0.
      autorewrite with var_db. Actor.simplify.
  * Actor.simplify.
    apply step_equiv_step.
    constructor; eauto; try reflexivity.
    rewrite H0. autorewrite with var_db. Actor.simplify.

Qed.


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
  * apply EquivStep. constructor. 
  * apply EquivStep. constructor. 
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
    Network.Process.Equal
      (EPP.Process.epp B (Choreography.subst σ C))
      (Network.Process.subst (ChorEnv.find B σ) (EPP.Process.epp B C)).
Proof.
    induction C; intros B σ; simpl; auto;
        try (repeat Actor.Map.Tactics.reduce_eq_dec;
             subst; auto; fail).
    * (* LetIn *)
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

    * rewrite IHC1, IHC2.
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
      Actor.simplify.
      rewrite IHC1, IHC2.
      simpl.
      reflexivity.
Qed.

Lemma epp_val : forall A C,
    Choreography.Val C ->
    Network.Process.Val (EPP.Process.epp A C).
Proof.
    intros ? C HC.
    induction HC; simpl;
      try repeat constructor; auto.
    Actor.simplify; repeat constructor; auto.
Qed.

#[global] Instance equiv_step_Proper :
  Proper (Network.Process.Equal ==> Network.Label.Equiv ==> Network.Process.Equal ==> iff) equiv_step.
Admitted.

Lemma equiv_step_delay : forall A G0 D0 T0  p C1 C2 tau0 P2 l P2',
  ~ Actor.FSet.In A (Choreography.Choreography.actors C1) ->
  Choreography.Choreography.WellTyped G0 D0 T0 (Choreography.Choreography.LetIn p C1 C2) tau0 ->
  equiv_step P2 l P2' ->
  equiv_step
    (Network.Process.LetIn (EPP.Pattern.epp A p) (EPP.Process.epp A C1) P2)
    l
    (Network.Process.LetIn (EPP.Pattern.epp A p) (EPP.Process.epp A C1) P2').
Proof.
      intros A G0 D0 T0 p C1 C2 tau0 P2 l P2'.
      intros Hin HWT Hequiv.
      inversion HWT; subst; clear HWT.
      inversion H3; subst; clear H3.

      assert (HC1 : Network.Process.Equiv (EPP.Process.epp A C1) (unit_process tau)).
      {
        erewrite epp_unit_process; eauto.
        reflexivity.
      }
      eapply equiv_step_LetInC2; eauto.

      eapply epp_unit_pattern; eauto.
      { rewrite <- in_typ_in_pat_iff; eauto.
        intros Hin0.
        eapply in_typ_in_chor in Hin0; eauto.
      }
Qed.

Lemma equiv_step_pair_delay : forall A C1 G0 D0 T0 P2 l P2' tau0,
  Choreography.Val C1 ->
  Choreography.Choreography.WellTyped G0 D0 T0 C1 tau0 ->
  equiv_step P2 l P2' ->
  equiv_step
    (Network.Process.Pair (EPP.Process.epp A C1) P2)
    l
    (Network.Process.Pair (EPP.Process.epp A C1) P2').
Proof.
    intros.
    apply value_ret_value with (B := A) in H.
    destruct H as [v [Hequiv Hval]].
    eapply equiv_step_PairC2; eauto.
Qed.


Lemma soundness_local : forall C A refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Label.Loc A) C' refs' cfg' ->
    forall G D T tau,
    Choreography.WellTyped G D T C tau ->
    equiv_step (EPP.Process.epp A C) (Network.Label.Internal (refs!!A) cfg (refs'!!A) cfg') (EPP.Process.epp A C').
Proof.
    intros ? ? ? ? ? ? ? Hstep.
    dependent induction Hstep; intros G D T0 tau HWT; simpl.
    * inversion HWT; subst; clear HWT.
      eapply equiv_step_LetInC1; eauto; try reflexivity.
    * Actor.simplify.
      rewrite epp_subst. 
      ChorEnv.simplify.
      apply step_equiv_step.
      apply Network.Process.LetInB; simpl; auto.
      reflexivity.

    * (* DELAY *)
      eapply equiv_step_delay; eauto.
      { intros Hin. apply (H A). simpl. Actor.simplify. }

      inversion HWT; subst; clear HWT.
      eapply IHHstep; eauto.
        

    * Actor.simplify.
      rewrite H0. ChorEnv.simplify.
      apply step_equiv_step.
      constructor; auto.
    * inversion HWT; subst; clear HWT.
      apply equiv_step_PairC1; try reflexivity.
      eapply IHHstep; eauto.
    
    * inversion HWT; subst; clear HWT.
      eapply equiv_step_pair_delay; eauto.

    * rewrite H0. ChorEnv.simplify; subst.
      { apply step_equiv_step. constructor; auto. }
      { apply step_equiv_step. constructor; auto. }
    * Actor.simplify.
      rewrite H0.
      ChorEnv.simplify.
      apply step_equiv_step.
      constructor; auto;
        reflexivity.
Qed.

Lemma soundness_send : forall C A e B refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    forall G D T tau,
    Choreography.WellTyped G D T C tau ->
    A <> B ->
    equiv_step (EPP.Process.epp A C) (Network.Label.Send e B) (EPP.Process.epp A C').
Proof.
  intros ? ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep; 
    intros G0 D0 T0 tau0 HWT Hneq; simpl.
  * eapply equiv_step_LetInC1; eauto;
      try reflexivity.
    inversion HWT; subst; clear HWT.
    eapply IHHstep; eauto.
  * (* DELAY *)
    eapply equiv_step_delay; eauto.
    { intros Hin. apply (H A). simpl. Actor.simplify. }

    inversion HWT; subst; clear HWT.
    eapply IHHstep; eauto.

  * eapply equiv_step_PairC1; eauto; try reflexivity.
    inversion HWT; subst; clear HWT.
    eapply IHHstep; eauto.
    
  * inversion HWT; subst; clear HWT.
    eapply equiv_step_pair_delay; eauto.
  
  * Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
    
Qed.

Lemma soundness_receive : forall C A e B refs cfg C' refs' cfg',
    A <> B ->
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    forall G D T tau,
    Choreography.WellTyped G D T C tau ->
    equiv_step (EPP.Process.epp B C) (Network.Label.Receive A e) (EPP.Process.epp B C').
Proof.
  intros ? ? ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep; 
    intros G0 D0 T0 tau0 HWT; simpl.
  * eapply equiv_step_LetInC1; eauto;
      try reflexivity.
    inversion HWT; subst; clear HWT.
    eapply IHHstep; eauto.
  * (* DELAY *)
    eapply equiv_step_delay; eauto.
    { intros Hin. apply (H0 B). simpl. Actor.simplify. }

    inversion HWT; subst; clear HWT.
    eapply IHHstep; eauto.

  * eapply equiv_step_PairC1; eauto; try reflexivity.
    inversion HWT; subst; clear HWT.
    eapply IHHstep; eauto.
    
  * inversion HWT; subst; clear HWT.
    eapply equiv_step_pair_delay; eauto.
  
  * Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
Qed.


Lemma expr_subst_empty :  forall e σ,
  Var.Map.Empty σ ->
  Expr.Substitution.subst σ e = e.
Admitted.

Lemma process_subst_empty :  forall P σ,
  Var.Map.Empty σ ->
  Network.Process.subst σ P = P.
Proof.
  induction P; intros; simpl; auto;
    try rewrite IHP1;
    try rewrite IHP2;
    try rewrite expr_subst_empty; auto.
  * Var.simplify.
    Var.solve.
    destruct (Var.Map.FSetProofs.in_dec z (Expr.Pattern.vars t)); auto.
Qed.

Lemma epp_step_equiv : forall C refs cfg l C' refs' cfg' D,
  Choreography.step C refs cfg l C' refs' cfg' ->
  ~ Actor.FSet.In D (Choreography.Label.actors l) ->
  Network.Process.Equiv (EPP.Process.epp D C) (EPP.Process.epp D C').
Proof.
  intros ? ? ? ? ? ? ? ? Hstep Hin.
  dependent induction Hstep; subst; simpl.
  * rewrite IHHstep; auto. reflexivity.
  * simpl in *. Actor.simplify.
    transitivity (EPP.Process.epp D C).
    2:{
      apply Equal_Equiv.
      rewrite subst_local.
      ChorEnv.simplify.
      rewrite process_subst_empty; auto with var_db.
      reflexivity.
    }
Admitted.


Print equiv_step.

Definition network_equiv N N' := forall A P P',
  Actor.Map.MapsTo A P N ->
  Actor.Map.MapsTo A P' N' ->
  (* domains also need to be equal *)
  Network.Process.Equiv P P'.


Definition network_equiv_step N1 refs1 cfg1 l N2 refs2 cfg2 :=
  exists N1' N2',
    network_equiv N1 N1'
    /\
    Network.Network.step N1' refs1 cfg1 l N2' refs2 cfg2
    /\
    network_equiv N2 N2'.


Lemma step_send_state : forall C refs cfg A e B C' refs' cfg',
  Choreography.step C refs cfg
      (Choreography.Label.Send A e B)
      C' refs' cfg' ->
  Expr.Val e /\ ChorEnv.Equal refs' refs /\ cfg' = cfg.
Admitted.

Lemma network_soundness_send : forall C refs cfg A e B C' refs' cfg' N,
  A <> B ->
  Choreography.step C refs cfg
      (Choreography.Label.Send A e B)
      C' refs' cfg' ->
  forall G D T tau, Choreography.WellTyped G D T C tau ->
  EPP.Network.EPP_N C N -> (* ∀ D, [C]_D -eps-> N[D] *)
  forall N', N' = (Actor.Map.add A (EPP.Process.epp A C')
         (Actor.Map.add B (EPP.Process.epp B C')
         N)) ->
  network_equiv_step N refs cfg
                    (Choreography.Label.Send A e B)
                    N' refs' cfg'
  (* N -eps-> N0 -send-> N0'
     N' -eps-> N0'
  *).
Proof.
  intros ? ? ? ? ? ? ? ? ? ?.
  intros Hneq Hstep.
  intros ? ? ? ? HWT HC.
  intros; subst.

  (* We know [C]_A -Send-> [C']_A *)
  assert (Hsend :
          equiv_step (EPP.Process.epp A C)
                     (Network.Label.Send e B)
                     (EPP.Process.epp A C')).
  { eapply soundness_send; eauto. }
  (* [C]_B -Recv-> [C']_B *)
  assert (Hrecv :
          equiv_step (EPP.Process.epp B C)
                     (Network.Label.Receive A e)
                     (EPP.Process.epp B C')).
  { eapply soundness_receive; eauto. }
  (* [C]_D -eps-> [C']_D *)
  assert (Hother : forall D, D <> A -> D <> B ->
            Network.Process.Equiv (EPP.Process.epp D C)
                                  (EPP.Process.epp D C')).
  { intros. eapply epp_step_equiv. eauto.
    simpl. Actor.simplify.
  }

  (*  N[D] -eps-> [C]_D *)
  rewrite Proofs.EPP_N_spec in HC.

  (* N[A] -eps-> [C]_A -Send-> [C']_A *)
  (* N[B] -eps-> [C]_B -Recv-> [C']_B *)
  (* N[D] -eps-> [C']_D *)
  (* Thus EPP_N C' (N[A ↦ [C']_A][B ↦ [C']_B])*)


  destruct Hsend as [PA [PA' [HPA [Hsend HPA']]]].
  destruct Hrecv as [PB [PB' [HPB [Hrecv HPB']]]].

  exists (Actor.Map.add A PA (Actor.Map.add B PB N)).
  exists (Actor.Map.add A PA' (Actor.Map.add B PB' N)).
  repeat split.
  { (* N == N[A ↦ PA, B ↦ PB ]*)
    admit (* true *).
  }
  2:{ (* N[A ↦ [C']_A,B ↦ [C']_B] == N[A ↦ PA', B ↦ PB']*)
    admit. (* true *)
  }

  edestruct (step_send_state)
    as [Hval [Hrefs Hcfg]]; eauto.

  eapply Network.Network.Send; eauto;
    Actor.solve.
Admitted.
  

Theorem soundness : forall l C C' refs cfg refs' cfg',
    Choreography.step C refs cfg l C' refs' cfg' ->
    forall tau, 
      Choreography.WellTyped ChorEnv.empty ChorEnv.empty refs C tau ->
    forall N,
      (forall D, Actor.FSet.In D (Choreography.Label.actors l) -> Actor.Map.In D N) ->
      EPP.Network.EPP_N C N ->
    exists N', network_equiv_step N refs cfg l N' refs' cfg'
              /\ EPP.Network.EPP_N C'  N'.
Proof.
  destruct l as [A e B | | | | ];
    intros ? ? ? ? ? ? Hstep tau HWT ? Hin HEPP_N.
  * (* Send *)
    Actor.Map.Tactics.compare A B.
    { (* self-send *) admit. }
    exists (Actor.Map.add A (EPP.Process.epp A C') (Actor.Map.add B (EPP.Process.epp B C') N)).
    split.
    2:{
      apply Proofs.EPP_N_spec.
      intros D PD HD.
      Actor.simplify.
      destruct HD as [[? ?] | HD]; subst; 
        try reflexivity.
      destruct HD as [? [[? ?] | [? HD]]]; subst;
        try reflexivity.
      (* D <> A and D <> B so [C']_D = [C]_D *)
      rewrite Network.Proofs.EPP_N_spec in HEPP_N.
      erewrite HEPP_N; eauto.
      eapply epp_step_equiv; eauto.
      { simpl. Actor.simplify. }
    }

    eapply network_soundness_send; eauto.


  * admit.
  * admit.
  * admit.
  * admit. 

Admitted.