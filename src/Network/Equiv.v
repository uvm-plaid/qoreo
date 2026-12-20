From Qoreo.Base Require Var.
From Qoreo.Expr Require Expr.
From Qoreo.Network Require ProcessCore.
From Stdlib Require Import Morphisms.

Inductive EqualR : ProcessCore.t -> ProcessCore.t -> Prop := .
#[global] Instance EqualRSym : Symmetric EqualR.
Proof. intros P1 P2 Heq. inversion Heq. Qed.

Definition Equal : ProcessCore.t -> ProcessCore.t -> Prop :=
  ProcessCore.Cong EqualR.

Inductive EquivR : ProcessCore.t -> ProcessCore.t -> Prop :=
| LetUnit : forall P,
    EquivR
      (ProcessCore.LetIn Expr.Pattern.Unit
        (ProcessCore.Ret Expr.Unit) P) P
| LetPair : forall p1 p2 P1 P2 P,
    EquivR
      (ProcessCore.LetIn (Expr.Pattern.Pair p1 p2)
        (ProcessCore.Pair P1 P2) P)
      (ProcessCore.LetIn p1 P1 (ProcessCore.LetIn p2 P2 P))
| PairR : forall e1 e2,
    EquivR
      (ProcessCore.Pair (ProcessCore.Ret e1) (ProcessCore.Ret e2))
      (ProcessCore.Ret (Expr.Pair e1 e2)).

Definition Equiv : ProcessCore.t -> ProcessCore.t -> Prop :=
  ProcessCore.Cong EquivR.

Lemma equiv_from_rule : forall P1 P2,
  EquivR P1 P2 ->
  Equiv P1 P2.
Proof.
  intros.
  eapply ProcessCore.BaseCong; eauto.
  reflexivity.
  reflexivity.
Qed.

Lemma equal_implies_equiv : forall P1 P2,
  Equal P1 P2 ->
  Equiv P1 P2.
Proof.
  intros P1 P2 H.
  induction H.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - inversion H0.
Qed.

#[global] Instance expr_substProper :
  Proper (Var.Map.Equal ==> eq ==> eq) Expr.Substitution.subst.
Admitted.

#[global] Instance substProper :
  Proper (Var.Map.Equal ==> Equal ==> Equal) ProcessCore.subst.
Proof.
  intros σ1 σ2 Hσ P1 P2 HP; subst.
  revert σ1 σ2 Hσ.
  induction HP; subst; intros ? ? Hσ; simpl; auto;
    try rewrite Hσ; try reflexivity.
  * constructor; auto.
    + apply IHHP1; auto.
    + apply IHHP2; auto. rewrite Hσ. reflexivity.
  * constructor; auto.
    + apply IHHP1; auto.
    + apply IHHP2; auto.
  * constructor; auto.
    + rewrite Hσ; auto.
    + apply IHHP1; auto.
    + apply IHHP2; auto.
  * constructor; auto.
    + apply IHHP1; auto.
    + apply IHHP2; auto.
  * inversion H.
Qed.
