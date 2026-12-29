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
| Unit : t
| Pair : t -> t -> t
| Send : Expr.t -> Actor.t -> t
| Receive : Actor.t -> t
| EPR : Actor.t -> t
| SendIf : Expr.t -> Actor.FSet.t -> t -> t -> t
| ReceiveIf : Actor.t -> t -> t -> t.

Inductive Val : t -> Prop :=
| VRet : forall e, Val (Ret e)
| VUnit : Val Unit
| VPair : forall V1 V2,
  Val V1 -> Val V2 -> Val (Pair V1 V2).

Fixpoint subst (σ : Var.Map.t Expr.t) (P : t) : t :=
  match P with
  | LetIn p P1 P2 =>
      LetIn p (subst σ P1)
        (subst (Var.Map.setminus (Expr.Pattern.vars p) σ) P2)
  | Ret e => Ret (Expr.Substitution.subst σ e)
  | Unit => Unit
  | Pair P1 P2 => Pair (subst σ P1) (subst σ P2)
  | Send e B => Send (Expr.Substitution.subst σ e) B
  | Receive B => Receive B
  | EPR B => EPR B
  | SendIf e tgts P1 P2 =>
      SendIf (Expr.Substitution.subst σ e) tgts (subst σ P1) (subst σ P2)
  | ReceiveIf B P1 P2 => ReceiveIf B (subst σ P1) (subst σ P2)
  end.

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
| WTUnit : forall Γ Δ Θ,
    Var.Map.Empty Δ ->
    Var.Map.Empty Θ ->
    WellTyped Γ Δ Θ Unit Expr.Typ.Unit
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

Module Cong.
  Inductive t (R : Process.t -> Process.t -> Prop) :
    Process.t -> Process.t -> Prop :=
  | CLetIn : forall p1 p2 P1 P1' P2 P2',
      p1 = p2 ->
      t R P1 P1' ->
      t R P2 P2' ->
      t R (Process.LetIn p1 P1 P2) (Process.LetIn p2 P1' P2')
  | CRet : forall e1 e2,
      e1 = e2 ->
      t R (Process.Ret e1) (Process.Ret e2)
  | CUnit :
      t R Process.Unit Process.Unit
  | CPair : forall P1 P1' P2 P2',
      t R P1 P1' ->
      t R P2 P2' ->
      t R (Process.Pair P1 P2) (Process.Pair P1' P2')
  | CSend : forall e A B,
      A = B ->
      t R (Process.Send e A) (Process.Send e B)
  | CReceive : forall A B,
      A = B ->
      t R (Process.Receive A) (Process.Receive B)
  | CEPR : forall A B,
      A = B ->
      t R (Process.EPR A) (Process.EPR B)
  | CSendIf : forall e1 e2 tgts1 tgts2 P1 P1' P0 P0',
      e1 = e2 ->
      t R P1 P1' ->
      t R P0 P0' ->
      Actor.FSet.Equal tgts1 tgts2 ->
      t R
        (Process.SendIf e1 tgts1 P1 P0)
        (Process.SendIf e2 tgts2 P1' P0')
  | CReceiveIf : forall A B P1 P1' P0 P0',
      A = B ->
      t R P1 P1' ->
      t R P0 P0' ->
      t R (Process.ReceiveIf A P1 P0) (Process.ReceiveIf B P1' P0')
  | BaseCong : forall P1 P2,
      R P1 P2 ->
      t R P1 P2.

  Inductive Closure R : Process.t -> Process.t -> Prop :=
    (*| CBase : forall P1 P2,
      t R P1 P2 ->
      Closure R P1 P2
      *)
    | CRefl : forall P1 P2,
      P1 = P2 ->
      Closure R P1 P2
    | CTrans : forall P1 P2 P3,
      t R P1 P2 ->
      Closure R P2 P3 ->
      Closure R P1 P3.



  #[global] Instance CongRefl : forall R, Reflexive (Cong.t R).
  Proof.
    intros R x.
    induction x; constructor; auto.
    reflexivity.
  Qed.
  #[global] Instance ClosRefl : forall R, Reflexive (Cong.Closure R).
  Proof.
    intros R x.
    apply Cong.CRefl. reflexivity.
  Qed.


  Lemma CBase : forall R P1 P2,
    t R P1 P2 ->
    Closure R P1 P2.
  Proof.
    intros ? ? ? ?.
    eapply CTrans; eauto.
    reflexivity.
  Qed.


  #[global] Instance CongTrans : forall R, Transitive (Cong.Closure R).
  Proof.
    intros R P1 P2 P3 H12 H13.
    revert P3 H13.
    induction H12; intros ? H13; subst; auto.
    eapply Cong.CTrans; eauto.
  Qed.


  #[global] Instance CongSymm : forall R,
    Symmetric R -> Symmetric (Cong.t R).
  Proof.
    intros R Hsym P1 P2 Hcong.
    induction Hcong; subst; try (constructor; auto; fail).
    * constructor; auto.
      symmetry; auto.
  Qed.

  #[global] Instance ClosureSymm : forall R,
    Symmetric R -> Symmetric (Cong.Closure R).
  Proof.
    intros R Hsym P1 P2 Hcong.
    induction Hcong; subst; try (constructor; auto; fail).
    * rewrite IHHcong.
      eapply CBase; auto.
      symmetry; auto.
  Qed.


  #[global] Instance LetInCongProper : forall R,
    Proper (eq ==> Cong.t R ==> Cong.t R ==> Cong.t R) Network.Process.LetIn.
  Proof.
    intros R ? p ? P1 P1' H1 P2 P2' H2; subst.
    constructor; auto.
  Qed.
  #[global] Instance PairCongProper : forall R,
    Proper (Cong.t R ==> Cong.t R ==> Cong.t R) Pair.
  Proof.
    intros R P1 P1' H1 P2 P2' H2.
    constructor; auto.
  Qed.


  #[global] Instance SendIfCongProper : forall R,
    Proper
    (eq ==> Actor.FSet.Equal ==> Cong.t R ==> Cong.t R ==> Cong.t R)
    SendIf.
  Proof.
    intros R ? ? ? ? ? ? ? ? ? ? ? ?; subst.
    constructor; auto.
  Qed.

  #[global] Instance ReceiveIfCongProper : forall R,
    Proper
    (eq ==> Cong.t R ==> Cong.t R ==> Cong.t R)
    ReceiveIf.
  Proof.
    intros R ? ? ? ? ? ? ? ? ?; subst.
    constructor; auto.
  Qed.


End Cong.


(* Equality *)
Inductive EqualR : Process.t -> Process.t -> Prop := .
#[global] Instance EqualRSym : Symmetric EqualR.
Proof. intros P1 P2 Heq. inversion Heq. Qed.

Definition Equal : Process.t -> Process.t -> Prop :=
  Cong.Closure EqualR.

(* Epsilon equivalence *)

Inductive EpsilonR : Process.t -> Process.t -> Prop :=
| LetUnit : forall P,
    EpsilonR
      (Process.LetIn Expr.Pattern.Unit Unit P) P
| LetPair : forall p1 p2 P1 P2 P,
    EpsilonR
      (Process.LetIn (Expr.Pattern.Pair p1 p2)
        (Process.Pair P1 P2) P)
      (Process.LetIn p1 P1 (Process.LetIn p2 P2 P))
(*| LetPairRet : forall p1 p2 e1 e2 P,
    EpsilonR
      (Process.LetIn (Expr.Pattern.Pair p1 p2)
        (Ret (Expr.Pair e1 e2)) P)
      (Process.LetIn p1 (Ret e1)(Process.LetIn p2 (Ret e2) P))
      *)
(*| PairR : forall e1 e2,
    EpsilonR
      (Process.Pair (Process.Ret e1) (Process.Ret e2))
      (Process.Ret (Expr.Pair e1 e2)).
      *)
.

Definition Epsilon : Process.t -> Process.t -> Prop :=
  Cong.Closure EpsilonR.

  Lemma epsilon_of_R : forall P1 P2,
    EpsilonR P1 P2 ->
    Epsilon P1 P2.
  Proof.
    intros.
    (*eapply BaseCong; eauto.
    reflexivity.
    reflexivity.*)
    eapply Cong.CBase.
    eapply Cong.BaseCong; auto.
  Qed.




  (*
  #[global] Instance EpsilonREquiv :
    Proper (Equal ==> Equal ==> iff) EpsilonR.
  Proof.
    intros P1 P1' H1 P2 P2' H2.
    split; inversion 1; subst.
    * inversion H1; subst; clear H1.
*)


  #[global] Instance substProper_eq :
    Proper (Var.Map.Equal ==> eq ==> eq) Process.subst.
  Proof.
    intros σ1 σ2 Hσ ? P ?; subst.
    revert σ1 σ2 Hσ.
    induction P; intros σ1 σ2 Hσ;
      simpl;
      try erewrite IHP1; eauto;
      try erewrite IHP2; eauto;
      try erewrite IHP3; eauto;
      try rewrite IHP; eauto;
      f_equal;
      try rewrite Hσ;
      auto;
      try reflexivity.
  Qed.



  #[global] Instance substProper' :
    Proper (Var.Map.Equal ==> Cong.t EqualR ==> Cong.t EqualR) Process.subst.
  Proof.
    intros σ1 σ2 Hσ P1 P2 HP; subst.
    revert σ1 σ2 Hσ.
    induction HP; intros ? ? Hσ; simpl;
    subst;
    try (constructor; auto; fail).
    * constructor; auto.
      rewrite Hσ. eapply IHHP2; auto.
      reflexivity.
    * rewrite Hσ; auto. reflexivity.
    * rewrite Hσ. reflexivity.
    * constructor; auto.
      rewrite Hσ; auto.
    * inversion H.
  Qed.

  #[global] Instance substProper :
    Proper (Var.Map.Equal ==> Equal ==> Equal) Process.subst.
  Proof.
    intros σ1 σ2 Hσ P1 P2 HP; subst.
    revert σ1 σ2 Hσ.
    (*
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
    *)
    induction HP; intros σ1 σ2 Hσ; subst.
    * apply Cong.CBase.
      rewrite Hσ.
      f_equiv; auto.
    * eapply Cong.CTrans; eauto.
      2:{ apply IHHP; eauto. }
      { eapply substProper'; eauto. reflexivity. }
  Qed.




(**************************)
(** Operational Semantics *)
(**************************)


Module Label.
  Inductive t :=
  | Internal : Var.Map.t nat -> Config.t -> 
               Var.Map.t nat -> Config.t -> t
  | Epsilon : t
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
  | EpsilonEquiv : Equiv Epsilon Epsilon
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
    * intros l. induction l;
      constructor; 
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

    | Eps : forall P1 P2,
      Cong.t EpsilonR P1 P2 ->
      step P1 Label.Epsilon P2

    | PairC1 : forall P1 P2 l P1' P2',
      step P1 l P1' ->
      Equal P2 P2' ->
      step (Pair P1 P2) l (Pair P1' P2')

    | PairC2 : forall P1 P2 l P1' P2',
      Val P1 ->
      Equal P1 P1' ->
      step P2 l P2' ->
      step (Pair P1 P2) l (Pair P1' P2')

    (*
    | PairB : forall v1 v2 T T' cfg cfg',
      Expr.Val v1 ->
      Expr.Val v2 ->

      Var.Map.Equal T' T ->
      cfg' = cfg ->

      step (Pair (Ret v1) (Ret v2))
           (Label.Internal T cfg T' cfg')
           (Ret (Expr.Pair v1 v2))
    *)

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
           Unit

    | ReceiveB : forall A v,
      Expr.Val v ->
      step (Receive A)
           (Label.Receive A v)
           (Ret v)

    | EPRB : forall B qB,
      (*qB > 0 ->*)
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

  Local Ltac Cong_inversion :=
    repeat match goal with
    | [ H : EqualR _ _ |- _ ] => inversion H
    | [ H : Cong.t EqualR (_ _) _ |- _ ] =>
      inversion H; subst; clear H
    | [ H : Cong.t EqualR _ (_ _) |- _ ] =>
      inversion H; subst; clear H
    | [ H : Cong.t EqualR Unit _ |- _ ] =>
      inversion H; subst; clear H
    | [ H : Cong.t EqualR _ Unit |- _ ] =>
      inversion H; subst; clear H
    end.
  (*
  Local Ltac Equal_inversion HP := 
      inversion HP; subst; clear HP;
      try match goal with
      | [ H : EqualR _ _ |- _ ] => inversion H
      end.

  Local Ltac Equal_congruence :=
      repeat match goal with
      | [ H : Cong.t _ ?P _ |- context[?P] ] =>
        rewrite H; clear H
      | [ H : Cong.t _ _ ?P |- context[?P] ] =>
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
  *)


(***********************)
(* Typeclass Instances *)
(***********************)
Module Properties.

  Lemma step_proper_label : forall P l P' l',
    Process.step P l P' ->
    Label.Equiv l l' ->
    Process.step P l' P'.
  Proof.
    intros P l P' l' Hstep.
    revert l'.
    induction Hstep; intros l' Hl;
      subst;
      try match goal with
      | [ Hl : Label.Equiv (_ _) _ |- _ ] =>
        inversion Hl; subst; clear Hl
      end;
      try (constructor; auto; fail).
    * 
      constructor; auto.
      Var.Map.Tactics.subst_map; auto.
    * 
      apply LetInB; auto.
      Var.Map.Tactics.subst_map; auto.
      reflexivity.
    * inversion Hl; subst; clear Hl.
      constructor; auto.
    * constructor; auto.
      Var.Map.Tactics.subst_map; auto.
    * constructor; auto.
      Var.Map.Tactics.subst_map; auto.
    * constructor; auto.
      transitivity tgts'; auto.
  Qed.

  #[global] Instance ValProper :
    Proper (Process.Equal ==> iff) Val.
  Admitted.

  Lemma step_cong_l : forall P l P',
    Process.step P l P' ->
    forall P0,
    Cong.t EqualR P P0 ->
    Process.step P0 l P'.
  Proof.
    intros P l P' Hstep.
    induction Hstep;
      intros ? HP; subst;
      Cong_inversion;
      try (econstructor; eauto; fail).

    * econstructor; eauto.
      (* P2'0 == P2 == P2' *)
      transitivity P2; [ symmetry; apply Cong.CBase; auto | ].
      auto.

    * econstructor; eauto.
      rewrite H0.
      f_equiv.
      apply Cong.CBase; auto.
    * constructor; auto.
      admit (* adjust *).


    *
      econstructor; eauto.
      rewrite <- H.
      symmetry; apply Cong.CBase; auto.

    * apply PairC2; eauto.
      + erewrite <- (ValProper P1 P1'0); auto.
        apply Cong.CBase; auto.
      + rewrite <- H0. symmetry.
        apply Cong.CBase; auto.

    * econstructor; eauto.
      + rewrite <- H11; auto.
      + rewrite <- H1; symmetry. apply Cong.CBase; auto.
      + rewrite <- H2; symmetry. apply Cong.CBase; auto.
          
    * econstructor; eauto.
      + rewrite H. destruct b; apply Cong.CBase; auto.
      + rewrite <- H0. symmetry; auto.

    * econstructor; eauto.
      rewrite H.
      destruct b; apply Cong.CBase; auto. 
  Admitted.

  Lemma step_equal_l : forall P l P',
    Process.step P l P' ->
    forall P0,
    Equal P P0 ->
    Process.step P0 l P'.
  Proof.
    intros P l P' Hstep P0 HP.
    revert l P' Hstep.
    induction HP; intros ? ? Hstep.
    * subst; auto.
    * apply IHHP. eapply step_cong_l; eauto. 
  Qed.   

  Lemma step_cong_r : forall P l P',
    Process.step P l P' ->
    forall P0,
    Cong.t EqualR P' P0 ->
    Process.step P l P0.
  Proof.
    intros P l P' Hstep.
    induction Hstep;
      intros ? HP; subst;
      Cong_inversion;
      try (econstructor; eauto; fail).

    * econstructor; eauto.
      rewrite H0; auto.
      apply Cong.CBase; auto.

    * econstructor; eauto.
      rewrite  <- H0. symmetry.
      apply Cong.CBase; auto.

    * constructor; auto.
      (* congruence of EpsilonR *) admit.


    * econstructor; eauto.
      rewrite H. apply Cong.CBase; auto.

    * apply PairC2; auto.
      { rewrite H0. apply Cong.CBase; auto. }

    * econstructor; eauto.
      + rewrite H0; auto.
      + rewrite H1; auto.
        apply Cong.CBase; auto.
      + rewrite H2; auto.
        apply Cong.CBase; auto.   

    * econstructor; eauto.
      + rewrite <- H. symmetry; apply Cong.CBase; auto.

    * econstructor; eauto.
      rewrite <- H.
      symmetry; apply Cong.CBase; auto.
  Admitted.


  Lemma step_equal_r : forall P l P',
    Process.step P l P' ->
    forall P0,
    Equal P' P0 ->
    Process.step P l P0.
  Proof.
    intros P l P' Hstep P0 HP'.
    revert l P Hstep.
    induction HP'; intros ? ? Hstep.
    * subst; auto.
    * apply IHHP'. eapply step_cong_r; eauto.
  Qed.
 
  Global Instance stepProper : Proper (Equal ==> Label.Equiv ==> Equal ==> iff) step.
  Proof.
    intros ? P ? l1 l2 Hl ? P' ?;
      subst.
    split; intros.
    * eapply step_proper_label; eauto.
      eapply step_equal_l; eauto.
      eapply step_equal_r; eauto.
    * symmetry in Hl.
      symmetry in H0.
      symmetry in H.
      eapply step_proper_label; eauto.
      eapply step_equal_l; eauto.
      eapply step_equal_r; eauto.
  Qed.


  (*
  Lemma cong_pair_inversion : forall P1 P2 P',
    Cong.t EpsilonR (Process.Pair P1 P2) P' ->
    exists P1' P2',
      P' = Process.Pair P1' P2'
      /\
      Cong.t EpsilonR P1 P1'
      /\
      Cong.t EpsilonR P2 P2'.
  Admitted.
  *)

  Lemma SendIf_cong_L : forall R b tgt P1 P1' P2,
    Cong.Closure R P1 P1' ->
    Cong.Closure R (SendIf b tgt P1 P2) (SendIf b tgt P1' P2).
  Proof.
    intros ? ? ? ? ? ? Hclos.
    revert P2.
    induction Hclos; intros.
    * subst. reflexivity.
    * apply Cong.CTrans with (P2 := SendIf b tgt P2 P0).
      { constructor; auto; reflexivity. }
      { apply IHHclos. }
  Qed. 
  Lemma SendIf_cong_R : forall R b tgt P1 P2 P2',
    Cong.Closure R P2 P2' ->
    Cong.Closure R (SendIf b tgt P1 P2) (SendIf b tgt P1 P2').
  Proof.
    intros ? ? ? ? ? ? Hclos.
    revert P1.
    induction Hclos; intros.
    * subst. reflexivity.
    * rewrite <- IHHclos.
      apply Cong.CBase. constructor; auto; reflexivity.
  Qed. 

  #[global] Instance SendIfClosureProper : forall R,
    Proper (eq ==> Actor.FSet.Equal ==> Cong.Closure R ==> Cong.Closure R ==> Cong.Closure R) SendIf.
  Proof.
    intros ? ? b ? tgt1 tgt2 Htgt P1 P1' HP1 P2 P2' HP2; subst.
    erewrite SendIf_cong_L; eauto.
    erewrite SendIf_cong_R; eauto.
    apply Cong.CBase. constructor; auto; reflexivity.
  Qed.

  Lemma ReceiveIf_cong_L : forall R src P1 P1' P2,
    Cong.Closure R P1 P1' ->
    Cong.Closure R (ReceiveIf src P1 P2) (ReceiveIf src P1' P2).
  Proof.
    intros ? ? ? ? ? Hclos.
    revert P2.
    induction Hclos as [A B Heq | A B C Hstep Hrest IH]; intros P2.
    * subst. reflexivity.
    * apply Cong.CTrans with (P2 := ReceiveIf src B P2).
      + constructor; auto; reflexivity.
      + apply IH.
  Qed.

  Lemma ReceiveIf_cong_R : forall R src P1 P2 P2',
    Cong.Closure R P2 P2' ->
    Cong.Closure R (ReceiveIf src P1 P2) (ReceiveIf src P1 P2').
  Proof.
    intros ? ? ? ? ? Hclos.
    revert P1.
    induction Hclos as [A B Heq | A B C Hstep Hrest IH]; intros P1.
    * subst. reflexivity.
    * apply Cong.CTrans with (P2 := ReceiveIf src P1 B).
      + constructor; auto; reflexivity.
      + apply IH.
  Qed.

  #[global] Instance ReceiveIfClosureProper : forall R,
    Proper (eq ==> Cong.Closure R ==> Cong.Closure R ==> Cong.Closure R) ReceiveIf.
  Proof.
    intros R src src' Hsrc P1 P1' HP1 P2 P2' HP2; subst.
    eapply (Cong.CongTrans R (ReceiveIf src' P1 P2)
      (ReceiveIf src' P1' P2) (ReceiveIf src' P1' P2')).
    - apply ReceiveIf_cong_L. exact HP1.
    - apply ReceiveIf_cong_R. exact HP2.
  Qed.


  Lemma Pair_cong_L : forall R P1 P1' P2,
    Cong.Closure R P1 P1' ->
    Cong.Closure R (Pair P1 P2) (Pair P1' P2).
  Proof.
    intros ? ? ? ? Hclos.
    revert P2.
    induction Hclos as [A B Heq | A B C Hstep Hrest IH]; intros P2.
    * subst. reflexivity.
    * apply Cong.CTrans with (P2 := Pair B P2).
      + constructor; auto; reflexivity.
      + apply IH.
  Qed.

  Lemma Pair_cong_R : forall R P1 P2 P2',
    Cong.Closure R P2 P2' ->
    Cong.Closure R (Pair P1 P2) (Pair P1 P2').
  Proof.
    intros ? ? ? ? Hclos.
    revert P1.
    induction Hclos as [A B Heq | A B C Hstep Hrest IH]; intros P1.
    * subst. reflexivity.
    * apply Cong.CTrans with (P2 := Pair P1 B).
      + constructor; auto; reflexivity.
      + apply IH.
  Qed.

  #[global] Instance PairClosureProper : forall R,
    Proper (Cong.Closure R ==> Cong.Closure R ==> Cong.Closure R) Pair.
  Proof.
    intros R P1 P1' HP1 P2 P2' HP2.
    eapply (Cong.CongTrans R (Pair P1 P2) (Pair P1' P2)
      (Pair P1' P2')).
    - apply Pair_cong_L. exact HP1.
    - apply Pair_cong_R. exact HP2.
  Qed.

  Lemma LetIn_cong_L : forall R p P1 P1' P2,
    Cong.Closure R P1 P1' ->
    Cong.Closure R (LetIn p P1 P2) (LetIn p P1' P2).
  Proof.
    intros ? ? ? ? ? Hclos.
    revert P2.
    induction Hclos as [A B Heq | A B C Hstep Hrest IH]; intros P2.
    * subst. reflexivity.
    * apply Cong.CTrans with (P2 := LetIn p B P2).
      + constructor; auto; reflexivity.
      + apply IH.
  Qed.

  Lemma LetIn_cong_R : forall R p P1 P2 P2',
    Cong.Closure R P2 P2' ->
    Cong.Closure R (LetIn p P1 P2) (LetIn p P1 P2').
  Proof.
    intros ? ? ? ? ? Hclos.
    revert P1.
    induction Hclos as [A B Heq | A B C Hstep Hrest IH]; intros P1.
    * subst. reflexivity.
    * apply Cong.CTrans with (P2 := LetIn p P1 B).
      + constructor; auto; reflexivity.
      + apply IH.
  Qed.

  #[global] Instance LetInClosureProper : forall R,
    Proper (eq ==> Cong.Closure R ==> Cong.Closure R ==> Cong.Closure R) LetIn.
  Proof.
    intros R p p' Hp P1 P1' HP1 P2 P2' HP2; subst.
    eapply (Cong.CongTrans R (LetIn p' P1 P2) (LetIn p' P1' P2)
      (LetIn p' P1' P2')).
    - apply LetIn_cong_L. exact HP1.
    - apply LetIn_cong_R. exact HP2.
  Qed.


End Properties.