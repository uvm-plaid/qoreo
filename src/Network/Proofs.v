
From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.

From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms (* for Proper *).
Require Import Stdlib.Program.Equality.

From Qoreo.Base Require Var Config ChorEnv.
From Qoreo.Expr Require Expr.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Import Network Shape EPP.
From Stdlib Require Import Morphisms (* for Proper *).

Module Label := Choreography.Label.
Module Choreography := Choreography.Choreography.

From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Require Import Stdlib.Structures.Equalities.
Import Actor.Map.Tactics.

Import Network.EPP.Network.



Lemma EPP_N_eq : forall N1 N2 C s,
  Actor.Map.Equal N1 N2 ->
  EPP_N s C N1 ->
  EPP_N s C N2.
Proof.
  intros N1 N2 C s Heq H1. revert N2 Heq.
  induction H1; intros N2 Heq.
  * apply EPP.Network.EPP_N_empty.
    rewrite <- Heq; auto.
  * rewrite Heq in *.
    eapply EPP_N_add; eauto.
    apply IHEPP_N.
    Actor.simplify.
Qed.

Global Instance EPP_N_Proper :
  Proper (eq ==> eq ==> Actor.Map.Equal ==> iff) EPP_N.
Proof.
  intros ? ? ? ? C ? N1 N2 HN; subst.
  split; intros;
    eapply EPP_N_eq; eauto.
  symmetry; auto.
Qed.

Lemma EPP_N_spec : forall C N s,
  EPP_N s C N <->
  forall D PD, Actor.Map.MapsTo D PD N ->
    Process.Epsilon PD (EPP.Process.epp D C s).
Proof.
  intros C N s.
  split; intros H.
  * induction H.
    { intros D PD Hmapsto.
      apply H in Hmapsto. contradiction.
    }
    intros D PD Hmapsto.
    compare D A.
    { (* D = A *)
      replace PD with PA; auto.
      {
        Actor.solve. congruence.
      }
    }
    { (* D <> A *)
      apply IHEPP_N.
      Actor.simplify.
    }

  * induction N using Actor.Map.Properties.map_induction.
    { apply EPP_N_empty; auto. }
    rename x into A, e into PA.
    Actor.simplify.
    apply (EPP_N_add s C A PA).
    { Actor.simplify. }
    { apply H. Actor.simplify. }

    Actor.simplify.
    rewrite Actor.Map.Proofs.remove_not_in; auto.
    apply IHN1; auto.
    {
      intros D PD Hmaps.
      apply H.
      Actor.simplify.
      compare A D.
      {
        exfalso. Actor.solve.
      }
      right. split; auto.
    }
Qed.


(* TODO: move to an appropriate choreography proofs module *)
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

Lemma remove_domain_eq : forall p X (σ : ChorEnv.t X) A,
  Var.Map.Equal
    (ChorEnv.find A (Choreography.Pattern.remove_domain p σ))
    (Var.Map.setminus (Expr.Pattern.vars (EPP.Pattern.epp A p)) (ChorEnv.find A σ)).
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


Lemma EPP_subst_neq : forall C A σ s,
    Var.Map.Empty (ChorEnv.find A σ) ->
    Process.Equal
      (EPP.Process.epp A (Choreography.subst σ C) s)
      (EPP.Process.epp A C s).
Proof.
  induction C; intros D0 σ s Hin;
    simpl; try reflexivity.
  * Actor.Map.Tactics.compare_in_next.
    + rewrite actors_subst_eq in Hin0.
      Actor.Map.Tactics.compare_in_next;
        try contradiction.
      f_equiv; auto.
      { apply IHC1; auto. }
      {
        apply IHC2; auto.
        rewrite remove_domain_eq.
        Var.simplify.
        rewrite Hin.
        Var.solve.
      }

    + rewrite actors_subst_eq in Hin0.
      Actor.Map.Tactics.compare_in_next;
        try contradiction.
      apply IHC2; auto.
      rewrite remove_domain_eq.
      Var.simplify.
      rewrite Hin.
      Var.solve.

  * Actor.simplify; auto.
    rewrite Expr.Substitution.expr_subst_Empty; auto.
    reflexivity.

  * destruct s; try reflexivity.
    rewrite IHC1; auto.
    rewrite IHC2; auto.
    reflexivity.
  * Actor.simplify;
    rewrite Expr.Substitution.expr_subst_Empty; auto;
    reflexivity.
  * Actor.simplify.
    { repeat rewrite actors_subst_eq.
      f_equiv.
      { apply Expr.Substitution.expr_subst_Empty; auto. }
      { apply IHC1; auto. }
      { apply IHC2; auto. }
    }
    Actor.Map.Tactics.compare_in_next;
      repeat rewrite actors_subst_eq in Hin0;
      Actor.Map.Tactics.compare_in_next;
        try contradiction.
    {
      rewrite IHC1; auto.
      rewrite IHC2; auto.
      reflexivity.
    }
    { reflexivity. }
Qed.


Lemma chor_epr_eq : forall T2 T1 T1' A B cfg cfg' q1 q2,
  ChorEnv.epr A B T1 cfg = (q1, q2, T1', cfg') ->
  ChorEnv.Equal T1 T2 ->
  exists T2', ChorEnv.epr A B T2 cfg = (q1, q2, T2', cfg') /\ ChorEnv.Equal T2' T1'.
Proof.
  intros ? ? ? ? ? ? ? ? ? Hepr Heq.
  unfold ChorEnv.epr.
  unfold ChorEnv.epr in Hepr.
  destruct (Config.epr_cfg cfg) as [[q1' q2'] cfg''] eqn:Hcfg.
  inversion Hepr; subst; clear Hepr.
  eexists.
  
  split.
  + reflexivity.
  + rewrite Heq. reflexivity.
Qed.

(* TODO: move to Base *)
Global Instance epr_Proper : Proper (eq ==> eq ==> ChorEnv.Equal ==> eq ==> RelationPairs.RelProd (RelationPairs.RelProd eq ChorEnv.Equal) eq) ChorEnv.epr.
Proof.
  intros ? A ? ? B ? T1 T2 HT ? cfg ?; subst.
  unfold ChorEnv.epr.
  split; split; simpl; unfold RelationPairs.RelCompFun; simpl; auto.
  rewrite HT. reflexivity.
Qed.

(* Move to Choreography.v *)
Lemma chor_step_Proper' : forall C Θ1 cfg l C' Θ1' cfg',
  Choreography.step C Θ1 cfg l C' Θ1' cfg' ->
  forall Θ2 Θ2',
    ChorEnv.Equal Θ1 Θ2 ->
    ChorEnv.Equal Θ1' Θ2' ->
    Choreography.step C Θ2 cfg l C' Θ2' cfg'.
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  induction Hstep; intros Θ2 Θ2' Heq Heq';
    try rewrite Heq in *;
    try rewrite Heq' in *;
    try (econstructor; eauto; fail).

  + (* EPR *)
    unfold ChorEnv.epr in *.
    destruct (Config.epr_cfg cfg) as [[idx1 idx2] cfg0]
      eqn:Hcfg.
    inversion H0; subst; clear H0.
    rewrite Heq in *; clear T Heq.
    clear T' Heq'.
    econstructor; eauto.
    unfold ChorEnv.epr. rewrite Hcfg. auto.

Qed.

Global Instance chor_step_Proper : Proper (eq ==> ChorEnv.Equal ==> eq ==> eq ==> eq ==> ChorEnv.Equal ==> eq ==> iff) (Choreography.step).
Proof.
  intros ? C ? Θ1 Θ2 HΘ ? cfg ? ? l ? ? C' ? Θ1' Θ2' HΘ' ? cfg' ?; subst.
  split; intros Hstep.
  * eapply chor_step_Proper'; eauto.
  * eapply chor_step_Proper'; eauto. symmetry; auto. symmetry; auto.
Qed.

Lemma EPP_N_weakening : forall s C N N',
  (forall A PA, Actor.Map.MapsTo A PA N' -> Actor.Map.MapsTo A PA N) ->
  EPP_N s C N ->
  EPP_N s C N'.
Proof.
  intros s C N N' Hsub HN.
  rewrite EPP_N_spec in *.
  intros D PD HD.
  apply HN.
  auto.
Qed.

Lemma EPP_N_remove : forall C A N s,
  EPP_N s C N -> 
  EPP_N s C (Actor.Map.remove A N).
Proof.
  intros.
  rewrite EPP_N_spec in *.
  intros D PD Hmapsto.
  Actor.simplify.
Qed.


Require Import Setoid.


(* TODO: move to FSet module *)
Definition actor_map {T} (f : Actor.t -> option (option T)) (X : Actor.FSet.t) N0 : Actor.Map.t T :=
  Actor.FSet.fold (fun A N => match f A with
                              | Some (Some v) => Actor.Map.add A v N
                              | Some None => Actor.Map.remove A N
                              | None => N
                              end)
                  X N0.
