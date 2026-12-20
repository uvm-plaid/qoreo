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

(*
Inductive Val : t -> Prop :=
| VRet : forall v, Expr.Val v -> Val (Ret v)
| VPair : forall v1 v2, Val v1 -> Val v2 -> Val (Pair v1 v2).
*)

Inductive WellTyped :
  Var.Map.t Expr.Typ.t -> Var.Map.t Expr.Typ.t -> Var.Map.t nat ->
  t -> Expr.Typ.t -> Prop :=
| WTLetIn : forall Δ1 Δ2 Δ2' Γ' Θ1 Θ2 τ Γ Δ Θ p P1 P2 τ',
    WellTyped Γ Δ1 Θ1 P1 τ ->
    Expr.Pattern.Extends Γ Δ2 p τ Γ' Δ2' ->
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

(**************)
(* Congruence *)
(**************)

Inductive Cong (R : Process.t -> Process.t -> Prop) :
  Process.t -> Process.t -> Prop :=
| CLetIn : forall p1 p2 P1 P1' P2 P2',
    p1 = p2 ->
    Cong R P1 P1' ->
    Cong R P2 P2' ->
    Cong R (Process.LetIn p1 P1 P2) (Process.LetIn p2 P1' P2')
| CRet : forall e1 e2,
    e1 = e2 ->
    Cong R (Process.Ret e1) (Process.Ret e2)
| CPair : forall P1 P1' P2 P2',
    Cong R P1 P1' ->
    Cong R P2 P2' ->
    Cong R (Process.Pair P1 P2) (Process.Pair P1' P2')
| CSend : forall e A B,
    A = B ->
    Cong R (Process.Send e A) (Process.Send e B)
| CReceive : forall A B,
    A = B ->
    Cong R (Process.Receive A) (Process.Receive B)
| CEPR : forall A B,
    A = B ->
    Cong R (Process.EPR A) (Process.EPR B)
| CSendIf : forall e1 e2 tgts1 tgts2 P1 P1' P0 P0',
    e1 = e2 ->
    Cong R P1 P1' ->
    Cong R P0 P0' ->
    Actor.FSet.Equal tgts1 tgts2 ->
    Cong R
      (Process.SendIf e1 tgts1 P1 P0)
      (Process.SendIf e2 tgts2 P1' P0')
| CReceiveIf : forall A B P1 P1' P0 P0',
    A = B ->
    Cong R P1 P1' ->
    Cong R P0 P0' ->
    Cong R (Process.ReceiveIf A P1 P0) (Process.ReceiveIf B P1' P0')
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


  #[global] Instance LetInCongProper : forall R,
    Proper (eq ==> Process.Cong R ==> Process.Cong R ==> Process.Cong R) Network.Process.LetIn.
  Proof.
    intros ? ? ?  ? ? ? ? ? ?; subst.
    apply CLetIn; auto.
  Qed.
  #[global] Instance PairCongProper : forall R,
    Proper (Network.Process.Cong R ==> Network.Process.Cong R ==> Network.Process.Cong R) Network.Process.Pair.
  Proof.
    intros ? ? ?  ? ? ?.
    constructor; auto.
  Qed.

  #[global] Instance SendIfCongProper : forall R,
    Proper
    (eq ==> Actor.FSet.Equal ==> Cong R ==> Cong R ==> Cong R)
    SendIf.
    Admitted.

  #[global] Instance ReceiveIfCongProper : forall R,
    Proper
    (eq ==> Cong R ==> Cong R ==> Cong R)
    ReceiveIf.
  Admitted.

(* Equality *)
Inductive EqualR : Process.t -> Process.t -> Prop := .
#[global] Instance EqualRSym : Symmetric EqualR.
Proof. intros P1 P2 Heq. inversion Heq. Qed.

Definition Equal : Process.t -> Process.t -> Prop :=
  Cong EqualR.

(* Epsilon equivalence *)

Inductive EquivR : Process.t -> Process.t -> Prop :=
| LetUnit : forall P,
    EquivR
      (Process.LetIn Expr.Pattern.Unit
        (Process.Ret Expr.Unit) P) P
| LetPair : forall p1 p2 P1 P2 P,
    EquivR
      (Process.LetIn (Expr.Pattern.Pair p1 p2)
        (Process.Pair P1 P2) P)
      (Process.LetIn p1 P1 (Process.LetIn p2 P2 P))
| PairR : forall e1 e2,
    EquivR
      (Process.Pair (Process.Ret e1) (Process.Ret e2))
      (Process.Ret (Expr.Pair e1 e2)).

Definition Equiv : Process.t -> Process.t -> Prop :=
  Cong EquivR.

Lemma equiv_of_R : forall P1 P2,
  EquivR P1 P2 ->
  Equiv P1 P2.
Proof.
  intros.
  eapply BaseCong; eauto.
  reflexivity.
  reflexivity.
Qed.

Lemma equal_implies_equiv : forall P1 P2,
  Equal P1 P2 ->
  Equiv P1 P2.
Proof.
  intros P1 P2 H.
  induction H; try (constructor; auto; fail).
  inversion H0.
Qed.

#[global] Instance expr_substProper :
  Proper (Var.Map.Equal ==> eq ==> eq) Expr.Substitution.subst.
Admitted.

#[global] Instance substProper :
  Proper (Var.Map.Equal ==> Equal ==> Equal) Process.subst.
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


(**************************)
(** Operational Semantics *)
(**************************)


Module Label.
  Inductive t :=
  | Internal : Var.Map.t nat -> Config.t -> 
               Var.Map.t nat -> Config.t -> t
  | Send : Expr.t -> Actor.t -> t
  | Receive : Actor.t -> Expr.t -> t
  | EPR  : Actor.t -> nat -> t
  | SendIf : bool -> Actor.FSet.t -> t
  | ReceiveIf : bool -> Actor.t -> t.

  Inductive Equiv : t -> t -> Prop :=
  | InternalEquiv : forall T1 T1' T2 T2' cfg1 cfg2,
    Var.Map.Equal T1 T1' ->
    Var.Map.Equal T2 T2' ->
    Equiv (Internal T1 cfg1 T2 cfg2) (Internal T1' cfg1 T2' cfg2)
  | SendEquiv : forall e A,
    Equiv (Send e A) (Send e A)
  | ReceiveEquiv : forall A e,
    Equiv (Receive A e) (Receive A e)
  | EPREquiv : forall A q,
    Equiv (EPR A q) (EPR A q)
  | SendIfEquiv : forall b tgt1 tgt2,
    Actor.FSet.Equal tgt1 tgt2 ->
    Equiv (SendIf b tgt1) (SendIf b tgt2)
  | ReceiveIfEquiv :forall b A,
    Equiv (ReceiveIf b A) (ReceiveIf b A).

  #[global] Instance InternalProper : Proper (Var.Map.Equal ==> eq ==> Var.Map.Equal ==> eq ==> Equiv) Internal.
  intros T1 T1' HT1 ? cfg1 ? T2 T2' HT2 ? cfg2 ?; subst.
  constructor; auto.
  Qed.

  #[global] Instance SendIfProper : Proper (eq ==> Actor.FSet.Equal ==> Equiv) SendIf.
  intros ? ? ? T1 T2 HT; subst.
  constructor; auto.
  Qed.

  #[global] Instance EquivEquivalence : Equivalence Equiv.
  Proof.
    split.
    * intros l. induction l; constructor; 
      try reflexivity.
    * intros l1 l2 Hequiv.
      induction Hequiv; constructor; auto;
      symmetry; auto.
    * intros l1 l2 l3 H. revert l3.
      induction H; intros l3 H';
      inversion H'; subst; clear H';
      try (constructor; auto).
      + rewrite H. auto.
      + rewrite H0; auto.
      + rewrite H; auto. 
  Qed.
End Label.


(*****************)
(* Step relation *)
(*****************)

    Inductive step : Process.t -> Label.t -> Process.t -> Prop :=

    | RetC : forall e T cfg e' T' cfg',
      Expr.step e T cfg e' T' cfg' ->
      step (Ret e)
           (Label.Internal T cfg T' cfg')
           (Ret e')

    | LetInC : forall p P1 P2 l p' P1' P2',
      p = p' ->
      step P1 l P1' ->
      Equal P2 P2' ->
      step (LetIn p P1 P2)
           l
           (LetIn p' P1' P2')

    | LetInB : forall p v P2 T cfg P2' T' cfg',
      Expr.Val v ->
      Equal P2' (subst (Expr.Substitution.of_pattern p v) P2) ->
      Var.Map.Equal T' T ->
      cfg' = cfg ->
      step (LetIn p (Ret v) P2)
           (Label.Internal T cfg T' cfg')
           P2'

    | PairC1 : forall P1 P2 l P1' P2',
      step P1 l P1' ->
      Equal P2 P2' ->
      step (Pair P1 P2) l (Pair P1' P2')

    | PairC2 : forall v1 P2 l v1' P2',
      Expr.Val v1 ->
      v1 = v1' ->
      step P2 l P2' ->
      step (Pair (Ret v1) P2) l (Pair (Ret v1') P2')

    | PairB : forall v1 v2 T T' cfg cfg',
      Expr.Val v1 ->
      Expr.Val v2 ->

      Var.Map.Equal T' T ->
      cfg' = cfg ->

      step (Pair (Ret v1) (Ret v2))
           (Label.Internal T cfg T' cfg')
           (Ret (Expr.Pair v1 v2))

    | SendC : forall e B T cfg e' B' T' cfg',
      B = B' ->
      Expr.step e T cfg e' T' cfg' ->
      step (Send e B)
           (Label.Internal T cfg T' cfg')
           (Send e' B')

    | SendB : forall v B,
      Expr.Val v ->
      step (Send v B)
           (Label.Send v B)
           (Ret Expr.Unit)

    | ReceiveB : forall A v,
      Expr.Val v ->
      step (Receive A)
           (Label.Receive A v)
           (Ret v)

    | EPRB : forall B qB,
      step (EPR B)
           (Label.EPR B qB)
           (Ret (Expr.QRef qB))

    | SendIfC : forall e tgts P1 P2 T cfg T' cfg' e' tgts' P1' P2',
      Expr.step e T cfg e' T' cfg' ->
      Actor.FSet.Equal tgts tgts' ->
      Equal P1 P1' ->
      Equal P2 P2' ->
      step (SendIf e tgts P1 P2)
           (Label.Internal T cfg T' cfg')
           (SendIf e' tgts' P1' P2')

    
    | SendIfB : forall (b : bool) tgts tgts' P1 P2 P',
      Equal P' (if b then P1 else P2) ->
      Actor.FSet.Equal tgts tgts' ->
      step (SendIf (Expr.Bit b) tgts P1 P2)
           (Label.SendIf b tgts')
           P'

    | ReceiveIfB : forall src P1 P2 (b : bool) P',
      Equal P' (if b then P1 else P2) ->
      step (ReceiveIf src P1 P2)
           (Label.ReceiveIf b src)
           P'
    .

  Local Ltac Equal_inversion HP := 
      inversion HP; subst; clear HP;
      try match goal with
      | [ H : EqualR _ _ |- _ ] => inversion H
      end.

  Local Ltac Equal_congruence :=
      repeat match goal with
      | [ H : Cong _ ?P _ |- context[?P] ] =>
        rewrite H; clear H
      | [ H : Cong _ _ ?P |- context[?P] ] =>
        rewrite <- H; clear H

      | [ H : Var.Map.Equal ?T _ |- context[?T] ] =>
        rewrite H; clear H
      | [ H : Var.Map.Equal _ ?T |- context[?T] ] =>
        rewrite <- H; clear H

      | [ H : Actor.FSet.Equal ?T _ |- context[?T] ] =>
        rewrite H; clear H
      | [ H : Actor.FSet.Equal _ ?T |- context[?T] ] =>
        rewrite <- H; clear H
      end;
      auto; 
      try reflexivity.


  Lemma stepProper' : forall P l P',
    Process.step P l P' ->
    forall l' P0 P0',
    Label.Equiv l l' ->
    Equal P P0 ->
    Equal P' P0' ->
    Process.step P0 l' P0'.
  Proof.
    intros P l1 P' Hstep.
    induction Hstep;
      intros ? ? ? Hl HP HP'; subst.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP. 
      Equal_inversion HP'. 
      constructor.
      Equal_congruence.

    * Equal_inversion HP.
      Equal_inversion HP'.
      econstructor; eauto.
      Equal_congruence.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      Equal_inversion H9.
      eapply LetInB; eauto.
      { Equal_congruence. rewrite <- HP'. auto. }
      { Equal_congruence. }

    * Equal_inversion HP.
      Equal_inversion HP'.
      econstructor; eauto.
      Equal_congruence.

    * Equal_inversion HP.
      Equal_inversion H2.
      Equal_inversion HP'.
      Equal_inversion H2.
      eapply PairC2; auto.
    
    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      Equal_inversion H4.
      Equal_inversion H6.
      Equal_inversion HP'.
      apply PairB; auto.
      Equal_congruence.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      Equal_inversion HP'.
      apply SendC; auto.
      Equal_congruence.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      Equal_inversion HP'.
      apply SendB; auto.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      Equal_inversion HP'.
      apply ReceiveB; auto.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      Equal_inversion HP'.
      apply EPRB; auto.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      Equal_inversion HP'.
      apply SendIfC; auto;
        Equal_congruence.

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      apply SendIfB; auto.
      { rewrite <- HP'. rewrite H.
        destruct b; auto.
      }
      { Equal_congruence. }

    * inversion Hl; subst; clear Hl.
      Equal_inversion HP.
      apply ReceiveIfB; auto.
      rewrite <- HP'.
      rewrite H.
      destruct b; auto.
  Qed.


  Global Instance stepProper : Proper (Equal ==> Label.Equiv ==> Equal ==> iff) step.
  Proof.
    intros ? P ? l1 l2 Hl ? P' ?;
      subst.
    split; intros; eapply stepProper'; eauto; symmetry; auto.
  Qed.
