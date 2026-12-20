From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.
Require Import Setoid.

Module Pattern := Expr.Pattern.
Import Actor.Map.Tactics.

Inductive t : Type :=
| LetIn : Expr.Pattern.t -> t -> t -> t
| Ret : Expr.t -> t
| Pair : t -> t -> t
| Send : Expr.t -> Actor.t -> t
| Receive : Actor.t -> t
| EPR : Actor.t -> t
| SendIf : Expr.t -> Actor.FSet.t -> t -> t -> t
| ReceiveIf : Actor.t -> t -> t -> t.

Fixpoint subst (σ : Var.Map.t Expr.t) (P : t) : t :=
  match P with
  | LetIn p P1 P2 =>
      LetIn p (subst σ P1)
        (subst (Var.Map.setminus (Expr.Pattern.vars p) σ) P2)
  | Ret e => Ret (Expr.Substitution.subst σ e)
  | Pair P1 P2 => Pair (subst σ P1) (subst σ P2)
  | Send e B => Send (Expr.Substitution.subst σ e) B
  | Receive B => Receive B
  | EPR B => EPR B
  | SendIf e tgts P1 P2 =>
      SendIf (Expr.Substitution.subst σ e) tgts (subst σ P1) (subst σ P2)
  | ReceiveIf B P1 P2 => ReceiveIf B (subst σ P1) (subst σ P2)
  end.

Inductive Val : t -> Prop :=
| VRet : forall v, Expr.Val v -> Val (Ret v)
| VPair : forall v1 v2, Val v1 -> Val v2 -> Val (Pair v1 v2).

Inductive WellTyped :
  Var.Map.t Expr.Typ.t -> Var.Map.t Expr.Typ.t -> Var.Map.t nat ->
  t -> Expr.Typ.t -> Prop :=
| WTLetIn : forall Δ1 Δ2 Δ2' Γ' Θ1 Θ2 τ Γ Δ Θ p P1 P2 τ',
    WellTyped Γ Δ1 Θ1 P1 τ ->
    Pattern.Extends Γ Δ2 p τ Γ' Δ2' ->
    WellTyped Γ' Δ2' Θ2 P2 τ' ->
    Var.Map.Partition Δ Δ1 Δ2 ->
    Var.Map.Partition Θ Θ1 Θ2 ->
    WellTyped Γ Δ Θ (LetIn p P1 P2) τ'
| WTRet : forall Γ Δ Θ e τ,
    Expr.WellTyped Γ Δ Θ e τ ->
    WellTyped Γ Δ Θ (Ret e) τ
| WTPair : forall Δ1 Δ2 Θ1 Θ2 Γ Δ Θ C1 C2 τ1 τ2,
    WellTyped Γ Δ1 Θ1 C1 τ1 ->
    WellTyped Γ Δ2 Θ2 C2 τ2 ->
    Var.Map.Partition Δ Δ1 Δ2 ->
    Var.Map.Partition Θ Θ1 Θ2 ->
    WellTyped Γ Δ Θ (Pair C1 C2) (Expr.Typ.Tensor τ1 τ2)
| WTSend : forall Γ Δ Θ e τ B,
    Expr.WellTyped Γ Δ Θ e (Expr.Typ.BANG τ) ->
    WellTyped Γ Δ Θ (Send e B) Expr.Typ.Unit
| WTReceive : forall Γ Δ Θ B τ,
    Var.Map.Empty Δ ->
    Var.Map.Empty Θ ->
    WellTyped Γ Δ Θ (Receive B) (Expr.Typ.BANG τ)
| WTEPR : forall Γ Δ Θ B,
    Var.Map.Empty Δ ->
    Var.Map.Empty Θ ->
    WellTyped Γ Δ Θ (EPR B) Expr.Typ.QUBIT
| WTSendIf : forall Δ1 Δ2 Θ1 Θ2 Γ Δ Θ e tgts P1 P2 τ,
    Expr.WellTyped Γ Δ1 Θ1 e Expr.Typ.BIT ->
    WellTyped Γ Δ2 Θ2 P1 τ ->
    WellTyped Γ Δ2 Θ2 P2 τ ->
    Var.Map.Partition Δ Δ1 Δ2 ->
    Var.Map.Partition Θ Θ1 Θ2 ->
    WellTyped Γ Δ Θ (SendIf e tgts P1 P2) τ
| WTReceiveIf : forall Γ Δ Θ src P1 P2 τ,
    WellTyped Γ Δ Θ P1 τ ->
    WellTyped Γ Δ Θ P2 τ ->
    WellTyped Γ Δ Θ (ReceiveIf src P1 P2) τ.

Lemma WellTypedProper' : forall Γ1 Δ1 Θ1 P τ,
  WellTyped Γ1 Δ1 Θ1 P τ ->
  forall Γ2 Δ2 Θ2,
    Var.Map.Equal Γ1 Γ2 ->
    Var.Map.Equal Δ1 Δ2 ->
    Var.Map.Equal Θ1 Θ2 ->
    WellTyped Γ2 Δ2 Θ2 P τ.
Proof.
  intros ? ? ? ? ? HWT.
  induction HWT; intros ? ? ? Heq1 Heq2 Heq3;
    try (econstructor; eauto;
      try apply IHHWT1;
      try apply IHHWT2;
      try apply IHHWT3;
      try rewrite <- Heq1;
      try rewrite <- Heq2;
      try rewrite <- Heq3;
      try reflexivity;
      auto; fail).
  * rewrite Heq1, Heq2, Heq3 in *.
    econstructor; eauto.
    apply IHHWT1; auto; try reflexivity.
  * rewrite Heq1, Heq2, Heq3 in *.
    econstructor; eauto.
  * rewrite Heq1, Heq2, Heq3 in *.
    econstructor; eauto.
    - apply IHHWT1; auto; try reflexivity.
    - apply IHHWT2; auto; try reflexivity.
Qed.

Global Instance WellTypedProper :
  Proper
    (Var.Map.Equal ==> Var.Map.Equal ==> Var.Map.Equal ==>
      eq ==> eq ==> iff) WellTyped.
Proof.
  intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?; subst.
  split; intros; eapply WellTypedProper'; eauto; symmetry; auto.
Qed.

Inductive Cong (R : t -> t -> Prop) : t -> t -> Prop :=
| CLetIn : forall p1 p2 P1 P1' P2 P2',
    p1 = p2 ->
    Cong R P1 P1' ->
    Cong R P2 P2' ->
    Cong R (LetIn p1 P1 P2) (LetIn p2 P1' P2')
| CRet : forall e1 e2,
    e1 = e2 ->
    Cong R (Ret e1) (Ret e2)
| CPair : forall P1 P1' P2 P2',
    Cong R P1 P1' ->
    Cong R P2 P2' ->
    Cong R (Pair P1 P2) (Pair P1' P2')
| CSend : forall e A B,
    A = B ->
    Cong R (Send e A) (Send e B)
| CReceive : forall A B,
    A = B ->
    Cong R (Receive A) (Receive B)
| CEPR : forall A B,
    A = B ->
    Cong R (EPR A) (EPR B)
| CSendIf : forall e1 e2 tgts1 tgts2 P1 P1' P0 P0',
    e1 = e2 ->
    Cong R P1 P1' ->
    Cong R P0 P0' ->
    Actor.FSet.Equal tgts1 tgts2 ->
    Cong R (SendIf e1 tgts1 P1 P0) (SendIf e2 tgts2 P1' P0')
| CReceiveIf : forall A B P1 P1' P0 P0',
    A = B ->
    Cong R P1 P1' ->
    Cong R P0 P0' ->
    Cong R (ReceiveIf A P1 P0) (ReceiveIf B P1' P0')
| BaseCong : forall P1 P1' P2 P2',
    Cong R P1' P1 ->
    R P1 P2 ->
    Cong R P2 P2' ->
    Cong R P1' P2'.

#[global] Instance CongRefl : forall R, Reflexive (Cong R).
Proof.
  intros R x.
  induction x; try constructor; auto.
  reflexivity.
Qed.

#[global] Instance CongTrans : forall R, Transitive (Cong R).
Proof.
  intros R P1 P2 P3 H12. revert P3.
  induction H12; subst; intros P3' H23; auto.
  * dependent induction H23.
    + constructor; auto.
    + eapply BaseCong; eauto.
  * dependent induction H23.
    + constructor; auto.
    + eapply BaseCong; eauto.
  * dependent induction H23.
    + constructor; auto. rewrite H0. auto.
    + eapply BaseCong; eauto.
  * dependent induction H23.
    + constructor; auto.
    + eapply BaseCong; eauto.
  * eapply BaseCong; eauto.
Qed.

#[global] Instance CongSymm : forall R, Symmetric R -> Symmetric (Cong R).
Proof.
  intros R Hsym P1 P2 Hcong.
  induction Hcong; subst; try (constructor; auto; fail).
  * constructor; auto. symmetry. auto.
  * apply Hsym in H.
    eapply BaseCong; eauto.
Qed.
