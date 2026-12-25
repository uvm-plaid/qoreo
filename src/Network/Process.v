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

  (*

  Inductive t (R ):=
  | Base :

  | LetIn1 :
    Expr.Pattern.t ->
    ProcessContext ->
    Process.t ->
    ProcessContext
  | LetIn2 :
    Expr.Pattern.t ->
    Process.t ->
    ProcessContext ->
    ProcessContext
  | Pair1 :
    ProcessContext ->
    Process.t ->
    ProcessContext
  | Pair2 : 
    Process.t ->
    ProcessContext ->
    ProcessContext
  | SendIf1 :
    Expr.t ->
    Actor.FSet.t ->
    ProcessContext ->
    Process.t ->
    ProcessContext
  | SendIf2 :
    Expr.t ->
    Actor.FSet.t ->
    Process.t ->
    ProcessContext ->
    ProcessContext
  | ReceiveIf1 :
    Actor.t ->
    ProcessContext ->
    Process.t ->
    ProcessContext
  | ReceiveIf2 :
    Actor.t ->
    Process.t ->
    ProcessContext ->
    ProcessContext
    .

  Fixpoint subst σ C :=
    match C with
    | Hole => Hole
    | LetIn1 p C1 P2 => LetIn1 p (subst σ C1) (Process.subst (Var.Map.setminus (Expr.Pattern.vars p) σ) P2)
    | LetIn2 p P1 C2 => LetIn2 p (Process.subst σ P1) (subst (Var.Map.setminus (Expr.Pattern.vars p) σ) C2)
    | Pair1 C1 P2 => Pair1 (subst σ C1) (Process.subst σ P2)
    | Pair2 P1 C2 => Pair2 (Process.subst σ P1) (subst σ C2)
    | SendIf1 e tgts C1 P2 =>
      SendIf1 (Expr.Substitution.subst σ e) tgts (subst σ C1) (Process.subst σ P2)
    | SendIf2 e tgts P1 C2 =>
      SendIf2 (Expr.Substitution.subst σ e) tgts (Process.subst σ P1) (subst σ C2)
    | ReceiveIf1 B C1 P2 =>
      ReceiveIf1 B (subst σ C1) (Process.subst σ P2)
    | ReceiveIf2 B P1 C2 =>
      ReceiveIf2 B (Process.subst σ P1) (subst σ C2)
    end.
  
  Fixpoint fill (C : ProcessContext) (P : Process.t) : Process.t :=
    match C with
    | Hole => P
    | LetIn1 p C1 P2 => Process.LetIn p (fill C1 P) P2
    | LetIn2 p P1 C2 => Process.LetIn p P1 (fill C2 P)
    | _ => P
    end.

  

  Inductive t R : Process.t -> Process.t -> Prop :=
  | Step : forall P1 P2 C P1' P2',
    P1 = fill C P1' ->
    P2 = fill C P2' ->
    R P1' P2' ->
    t R P1 P2.
  (*| CRefl : forall P1 P2,
    P1 = P2 ->
    t R P1 P2
  | CTrans : forall P1 P2 P3,
    t R P1 P2 ->
    t R P2 P3 ->
    t R P1 P3.
    *)
    *)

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
    (*
    intros R P1 P2 P3 H12. revert P3.
    induction H12; subst; intros P3' H23; auto.
    * dependent induction H23; subst.
      + eapply Trans; eauto.
      + eapply Trans. eapply BaseCong; eauto.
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
    *)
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
  Admitted.
  #[global] Instance PairCongProper : forall R,
    Proper (Cong.t R ==> Cong.t R ==> Cong.t R) Pair.
  (*Proof.
    intros ? ? ?  ? ? ?.
    constructor; auto.
  Qed.
  *)
  Admitted.


  #[global] Instance SendIfCongProper : forall R,
    Proper
    (eq ==> Actor.FSet.Equal ==> Cong.t R ==> Cong.t R ==> Cong.t R)
    SendIf.
  Admitted.

  #[global] Instance ReceiveIfCongProper : forall R,
    Proper
    (eq ==> Cong.t R ==> Cong.t R ==> Cong.t R)
    ReceiveIf.
  Admitted.

  (*
  (* TODO: move to proofs.v? *)
  Lemma subst_fill : forall C P σ,
    exists σ',
      Process.subst σ (fill C P)
      = fill (subst σ C) (Process.subst σ' P).
  Proof.
    induction C; intros P σ; simpl; auto;
      try (eexists; reflexivity).
    * destruct (IHC P σ) as [σ' IH].
      exists σ'. rewrite IH. auto.

    * edestruct IHC as [σ' IH].
      eexists. rewrite IH. reflexivity.
  Qed.
  *)

End Cong.

(*

Inductive TransClosure R : Process.t -> Process.t -> Prop :=
| Refl : forall P P', 
  P = P' ->
  TransClosure R P P'
| Trans : forall P1 P2 P3,
  Cong R P1 P2 ->
  TransClosure R P2 P3 ->
  TransClosure R P1 P3.
  *)





(* Equality *)
Inductive EqualR : Process.t -> Process.t -> Prop := .
#[global] Instance EqualRSym : Symmetric EqualR.
Proof. intros P1 P2 Heq. inversion Heq. Qed.

Definition Equal : Process.t -> Process.t -> Prop :=
  Cong.Closure EqualR.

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
| LetPairRet : forall p1 p2 e1 e2 P,
    EquivR
      (Process.LetIn (Expr.Pattern.Pair p1 p2)
        (Ret (Expr.Pair e1 e2)) P)
      (Process.LetIn p1 (Ret e1)(Process.LetIn p2 (Ret e2) P))
| PairR : forall e1 e2,
    EquivR
      (Process.Pair (Process.Ret e1) (Process.Ret e2))
      (Process.Ret (Expr.Pair e1 e2)).

Definition Equiv : Process.t -> Process.t -> Prop :=
  Cong.Closure EquivR.

  Lemma equiv_of_R : forall P1 P2,
    EquivR P1 P2 ->
    Equiv P1 P2.
  Proof.
    intros.
    (*eapply BaseCong; eauto.
    reflexivity.
    reflexivity.*)
    eapply Cong.CBase.
    eapply Cong.BaseCong; auto.
  Qed.

  Lemma equal_implies_equiv' : forall P1 P2,
    Cong.t EqualR P1 P2 ->
    Cong.t EquivR P1 P2.
  Proof.
    intros P1 P2 Hcong.
    induction Hcong; try constructor; auto.
    inversion H.
  Qed.


  Lemma equal_implies_equiv : forall P1 P2,
    Equal P1 P2 ->
    Equiv P1 P2.
  Proof.
    intros P1 P2 H.
    induction H; try (constructor; auto; fail).
    * eapply Cong.CTrans; eauto.
      apply equal_implies_equiv'; auto.
  Qed.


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

  Lemma subst_Empty : forall P σ,
    Var.Map.Empty σ ->
    Process.subst σ P = P.
  Proof.
    induction P; intros σ Hempty;
      simpl; auto;
      try rewrite IHP1;
      try rewrite IHP2; 
      try rewrite IHP3;
      try rewrite IHP;
      try rewrite Expr.Substitution.expr_subst_Empty;
      auto.
    Var.simplify.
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

  Local Ltac Cong_inversion :=
    repeat match goal with
    | [ H : EqualR _ _ |- _ ] => inversion H
    | [ H : Cong.t EqualR (_ _) _ |- _ ] =>
      inversion H; subst; clear H
    | [ H : Cong.t EqualR _ (_ _) |- _ ] =>
      inversion H; subst; clear H
    end.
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

  Lemma step_proper_label : forall P l P' l',
    Process.step P l P' ->
    Label.Equiv l l' ->
    Process.step P l' P'.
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

    *
      econstructor; eauto.
      rewrite <- H.
      symmetry; apply Cong.CBase; auto.

    * econstructor; eauto.
      + rewrite <- H11; auto.
      + rewrite <- H1; auto.
        symmetry; apply Cong.CBase; auto.
      + rewrite <- H2; auto.
        symmetry; apply Cong.CBase; auto.   

    * econstructor; eauto.
      + rewrite H. destruct b; apply Cong.CBase; auto.
      + rewrite <- H0. symmetry; auto.

    * econstructor; eauto.
      rewrite H.
      destruct b; apply Cong.CBase; auto. 
  Qed.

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


    * econstructor; eauto.
      rewrite H. apply Cong.CBase; auto.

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
  Qed.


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

Module Confluence.


  Lemma equivR_confluent : forall P P1,
      EquivR P P1 ->
      forall P2, EquivR P P2 ->
      P1 = P2.
  Proof.
    intros P P1 HP1.
    destruct HP1; intros ? HP2;
      inversion HP2; subst; clear HP2; auto.
  Qed.

  Lemma cong_ret_inversion : forall P e,
    Cong.t EquivR (Ret e) P ->
    P = Ret e.
  Proof.
    intros P e H.
    dependent induction H; auto.
    inversion H.
  Qed.

  Lemma cong_send_inversion : forall P e B,
    Cong.t EquivR (Send e B) P ->
    P = Send e B.
  Proof.
    intros P e B H.
    dependent induction H; auto.
    inversion H.
  Qed.

  Lemma cong_receive_inversion : forall P B,
    Cong.t EquivR (Receive B) P ->
    P = Receive B.
  Proof.
    intros P B H.
    dependent induction H; auto.
    inversion H.
  Qed.

  Lemma cong_epr_inversion :forall P A,
    Cong.t EquivR (Process.EPR A) P ->
    P = EPR A.
  Proof.
    intros P A H.
    dependent induction H; auto.
    inversion H.
  Qed.
  Lemma cong_sendif_inversion : forall b tgts P1 P2 P',
    Cong.t EquivR (Process.SendIf b tgts P1 P2) P' ->
    exists P1' P2' tgts',
      P' = Process.SendIf b tgts' P1' P2'
      /\
      Actor.FSet.Equal tgts tgts'
      /\
      Cong.t EquivR P1 P1'
      /\
      Cong.t EquivR P2 P2'.
  Proof.
    intros.
    dependent induction H.
    * eexists; eexists; eexists; split; try reflexivity.
      split; auto.
    * inversion H. 
  Qed.

  Lemma cong_receiveif_inversion : forall A P1 P2 P',
    Cong.t EquivR (Process.ReceiveIf A P1 P2) P' ->
    exists P1' P2',
      P' = Process.ReceiveIf A P1' P2'
      /\
      Cong.t EquivR P1 P1'
      /\
      Cong.t EquivR P2 P2'.
  Proof.
    intros.
    dependent induction H.
    * eexists; eexists; split; try reflexivity.
      split; auto.
    * inversion H.
  Qed. 
  Print Process.t.

  Lemma cong_letin_inversion : forall p P1 P2 P',
    Cong.t EquivR (Process.LetIn p P1 P2) P' ->
    (EquivR (Process.LetIn p P1 P2) P')
    \/
    exists P1' P2',
      P' = Process.LetIn p P1' P2'
      /\
      Cong.t EquivR P1 P1'
      /\
      Cong.t EquivR P2 P2'.
  Admitted.

  (*
  Lemma cong_pair_inversion : forall P1 P2 P',
    Cong.t EquivR (Process.Pair P1 P2) P' ->
    exists P1' P2',
      P' = Process.Pair P1' P2'
      /\
      Cong.t EquivR P1 P1'
      /\
      Cong.t EquivR P2 P2'.
  Admitted.
  *)

  Lemma cong_LetIn_unit_inversion : forall P P',
    Cong.t EquivR (LetIn Expr.Pattern.Unit (Ret Expr.Unit) P) P' ->
    P' = P \/
    (exists P0, P' = LetIn Expr.Pattern.Unit (Ret Expr.Unit) P0
                /\ Cong.t EquivR P P0
    ).
  Proof.
    intros.
    dependent induction H.
    * apply cong_ret_inversion in H0; subst.
      right.
      exists P2'. split; auto.
    * inversion H; subst; clear H.
      left; auto.
  Qed.


  Lemma cong_LetIn_pair_inversion : forall p1 p2 P1 P2 P P',
    Cong.t EquivR (LetIn (Expr.Pattern.Pair p1 p2) (Pair P1 P2) P) P' ->
    (P' = LetIn p1 P1 (LetIn p2 P2 P))
    \/
    (exists e1 e2 P0,
      P' = (LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P0)
      /\ P1 = Ret e1
      /\ P2 = Ret e2
      /\ Cong.t EquivR P P0
    )
    \/
    (exists P0 P1' P2',
      P' = (LetIn (Expr.Pattern.Pair p1 p2) (Pair P1' P2') P0)
      /\ Cong.t EquivR P1 P1'
      /\ Cong.t EquivR P2 P2'
      /\ Cong.t EquivR P P0
    ).
  Proof.
    intros.
    dependent induction H.
    * inversion H0; subst; clear H0.
      + right. right.
        do 3 eexists.
        split; [reflexivity | ].
        repeat split; auto.
      + inversion H; subst; clear H.
        right. left.
        eexists; eexists; eexists; split; try reflexivity.
        repeat split; auto.
    * inversion H; subst; clear H.
      left; auto.
  Qed. 


  Lemma cong_LetIn_ret_pair_inversion : forall p1 p2 e1 e2 P P',
    Cong.t EquivR (LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P) P' ->
    (P' = LetIn p1 (Ret e1) (LetIn p2 (Ret e2) P))
    \/
    (exists P0,
      P' = (LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P0)
      /\ Cong.t EquivR P P0
    ).
  Proof.
    intros.
    dependent induction H.
    * apply cong_ret_inversion in H0; subst.
      right. eexists. split; [reflexivity | ].
      auto.
    * inversion H; subst; clear H.
      left. auto.
  Qed.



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
  #[global] Instance ReceiveIfClosureProper : forall R,
    Proper (eq ==> Cong.Closure R ==> Cong.Closure R ==> Cong.Closure R) ReceiveIf.
  Proof.
  Admitted.
  #[global] Instance PairClosureProper : forall R,
    Proper (Cong.Closure R ==> Cong.Closure R ==> Cong.Closure R) Pair.
  Proof.
  Admitted.
  #[global] Instance LetInClosureProper : forall R,
    Proper (eq ==> Cong.Closure R ==> Cong.Closure R ==> Cong.Closure R) LetIn.
  Proof.
  Admitted.

  Lemma cong_equiv_confluent : forall P P1 P2,
      Cong.t EquivR P P1 ->
      Cong.t EquivR P P2 ->

      exists P0,
        Equiv P1 P0 /\
        Equiv P2 P0.
  Proof.
    induction P; intros P01 P02 H1 H2.
    * inversion H1; subst; clear H1.
      2:{
        inversion H; subst; clear H.
        +
          apply cong_LetIn_unit_inversion in H2.
          destruct H2 as [? | [P0 [? H0]]]; subst.
          { eexists; split; reflexivity. }
          exists P0. split; auto.
          { apply Cong.CBase; auto. }
          apply Cong.CBase. constructor. constructor.
        + apply cong_LetIn_pair_inversion in H2.
          destruct H2 as [? | [H2 | H2]].
          - subst. eexists; split; reflexivity.
          - destruct H2 as [? [? [? [? [? [? H2]]]]]];
              subst.
            exists (LetIn p1 (Ret x) (LetIn p2 (Ret x0) x1)).
            split.
            { apply Cong.CBase; constructor; try reflexivity.
              constructor; try reflexivity.
              auto.
            }
            {
              apply Cong.CBase. apply Cong.BaseCong.
              apply LetPairRet.
            }
          - destruct H2 as [P2' [P0' [P3' [? [H0 [H3 H2]]]]]];
              subst.
            (* RHS: let (p1,p2) = (P0',P3') in P2'
                      => let p1 = P0' in let p2 = P3' in P2'
              H01 : P0 => P0'
              H32 : P3 => P3'
              H21 : P2 => P2'
              LHS:
                let p1 = P0 in let p2 = P3 in P2
                => let p1 = P0' in let p2 = P3' in P2'
            *)
            exists (LetIn p1 P0' (LetIn p2 P3' P2')).
            split.
            {
              apply Cong.CBase. constructor; auto.
              constructor; auto.
            }
            {
              apply Cong.CBase. apply Cong.BaseCong.
              constructor.
            }

        + apply cong_LetIn_ret_pair_inversion in H2.
          destruct H2 as [? | [P02' [? H2]]];
            subst.
          { eexists; split; reflexivity. }
          exists (LetIn p1 (Ret e1) (LetIn p2 (Ret e2) P02')).
          split.
          {
            apply Cong.CBase.
            constructor; auto; try reflexivity.
            constructor; auto; try reflexivity.
          }
          {
            apply Cong.CBase.
            apply Cong.BaseCong.
            constructor.
          }
      }

      inversion H2; subst; clear H2.
      2:{
        inversion H; subst; clear H.
        + apply cong_ret_inversion in H6; subst.
          exists P2'. split; [ | apply Cong.CBase; auto ].
          { apply Cong.CBase. repeat constructor. }
        + inversion H6; subst; clear H6.
          { exists (LetIn p1 P1'0 (LetIn p0 P2'0 P2')).
            split.
            { apply Cong.CBase. apply Cong.BaseCong. constructor. }
            { apply Cong.CBase. constructor; auto. constructor; auto. }
          }
          {
            inversion H; subst; clear H.
            exists (LetIn p1 (Ret e1) (LetIn p0 (Ret e2) P2')).
            split.
            { apply Cong.CBase. apply Cong.BaseCong. constructor. }
            { apply Cong.CBase. constructor; auto; try reflexivity.
              constructor; auto; try reflexivity.
            }
          }

        + apply cong_ret_inversion in H6; subst.
          exists (LetIn p1 (Ret e1) (LetIn p0 (Ret e2) P2')).
            split.
            { apply Cong.CBase. apply Cong.BaseCong. constructor. }
            { apply Cong.CBase. constructor; auto; try reflexivity.
              constructor; auto; try reflexivity.
            }

      }

      destruct (IHP1 P1' P1'0) as [P01 [HP01 HP01']]; auto.
      destruct (IHP2 P2' P2'0) as [P02 [HP02 HP02']]; auto.
      exists (LetIn p0 P01 P02).
      rewrite HP01, HP01', HP02, HP02'.
      split; reflexivity.
    * apply cong_ret_inversion in H1; subst.
      apply cong_ret_inversion in H2; subst.
      eexists; split; reflexivity.
    * inversion H1; subst; clear H1.
      2:{
        inversion H; subst; clear H.
        inversion H2; subst; clear H2.
        2:{ inversion H; subst. eexists; split; reflexivity. }
        apply cong_ret_inversion in H1; subst.  
        apply cong_ret_inversion in H4; subst.
        exists (Ret (Expr.Pair e1 e2)).
        split; try reflexivity.
        { apply Cong.CBase. constructor. constructor. }
      }
      inversion H2; subst; clear H2.
      2:{
        inversion H; subst; clear H.
        apply cong_ret_inversion in H3; subst.  
        apply cong_ret_inversion in H5; subst.
        exists (Ret (Expr.Pair e1 e2)).
        split; try reflexivity.
        { apply Cong.CBase. constructor. constructor. }
      }
      destruct (IHP1 P1' P1'0) as [P01 [HP01 HP01']]; auto.
      destruct (IHP2 P2' P2'0) as [P02 [HP02 HP02']]; auto.
      exists (Pair P01 P02).
      rewrite HP01, HP01', HP02, HP02'.
      split; reflexivity.


    * apply cong_send_inversion in H1; subst.
      apply cong_send_inversion in H2; subst.
      eexists; split; reflexivity.
    * apply cong_receive_inversion in H1; subst.
      apply cong_receive_inversion in H2; subst.
      eexists; split; reflexivity.
    * apply cong_epr_inversion in H1; subst.
      apply cong_epr_inversion in H2; subst.
      eexists; split; reflexivity.
    * apply cong_sendif_inversion in H1; subst.
      destruct H1 as [P1' [P2' [tgts' [? [Htgts [HP1' HP2']]]]]].
      subst.
      apply cong_sendif_inversion in H2; subst.
      destruct H2 as [P1'' [P2'' [tgts'' [? [Htgts' [HP1'' HP2'']]]]]].
      subst.
      destruct (IHP1 P1' P1'') as [P01 [HP01 HP01']]; auto.
      destruct (IHP2 P2' P2'') as [P02 [HP02 HP02']]; auto.
      exists (SendIf t0 tgts' P01 P02).
      split.
      + rewrite HP01.
        rewrite HP02. reflexivity.
      + rewrite HP01'. rewrite HP02'.
        apply Cong.CBase; constructor; auto; try reflexivity.
        rewrite <- Htgts, <- Htgts'. reflexivity.

    * apply cong_receiveif_inversion in H1; subst.
      destruct H1 as [P1' [P2' [? [HP1' HP2']]]].
      subst.
      apply cong_receiveif_inversion in H2; subst.
      destruct H2 as [P1'' [P2'' [? [HP1'' HP2'']]]].
      subst.
      destruct (IHP1 P1' P1'') as [P01 [HP01 HP01']]; auto.
      destruct (IHP2 P2' P2'') as [P02 [HP02 HP02']]; auto.
      exists (ReceiveIf t0 P01 P02).
      split.
      + rewrite HP01. rewrite HP02. reflexivity.
      + rewrite HP01'. rewrite HP02'. reflexivity.
  Qed.

  Lemma cong_PairRet_inversion : forall e1 e2 P3,
    Cong.t EquivR (Pair (Ret e1) (Ret e2)) P3 ->
    P3 = (Pair (Ret e1) (Ret e2))
    \/
    P3 = Ret (Expr.Pair e1 e2).
  Admitted.
  Lemma equiv_ret_inversion : forall e P,
    Equiv (Ret e) P ->
    P = Ret e.
  Proof.
    intros e P H.
    dependent induction H; auto.
    apply cong_ret_inversion in H.
    auto.
  Qed.
  Lemma equiv_PairRet_inversion : forall e1 e2 P3,
    Equiv (Pair (Ret e1) (Ret e2)) P3 ->
    P3 = (Pair (Ret e1) (Ret e2))
    \/
    P3 = Ret (Expr.Pair e1 e2).
  Proof.
    intros ? ? ? H.
    dependent induction H.
    * left. auto. 
    * apply cong_PairRet_inversion in H.
      destruct H as [? | ?]; subst.
      + apply IHClosure; auto.
      + apply equiv_ret_inversion in H0; subst.
        auto.
  Qed.

  (*
  Lemma equiv_confluent : forall P P2,
      Equiv P P2 ->
      forall P1, Equiv P P1 ->

      exists P0,
        Equiv P1 P0 /\
        Equiv P2 P0.
  Proof.
    intros P P2 H.
    induction H; intros ? H1; subst.
    { exists P0. split; auto. reflexivity. }
    revert P2 P3 H H0 IHClosure.
    induction H1; intros ? ? P12 P23 IH; subst.
    {  exists P3. split; try reflexivity.
      rewrite <- P23.
      apply Cong.CBase; auto.
    }


    edestruct (cong_equiv_confluent P1 P2) as [P20 [HP20 HP20']];
        eauto.
    (*
    P1 -> P2 ==> P3
          |
          |=> P20  ==> P30
          |         /^
    P1 -> P0 ==> P4
    
    *)


    (* P0 => P20 
      thus by IH: exists P0, P1 => P0 /\ P4 => P0
    *)
    *)


  (* Maybe would be easier if we made the transitivity of Equiv to have a step in it? rather than generic transitivity... *)
  Lemma cong_equiv1_confluent : forall P P2,
      Equiv P P2 ->
      forall P1, Cong.t EquivR P P1 \/ Equiv P P1 ->

      exists P0,
        Equiv P1 P0 /\
        Equiv P2 P0.
  Proof.
    intros ? ? H.
    induction H; intros ? H1.
    * subst. exists P0. 
      split; try reflexivity.
      destruct H1; auto.
      apply Cong.CBase; auto.
    * destruct H1 as [H1 | H1].
      +
        (*
          P1 -> P2 => P3
                |     |=> P23
                |=> P02
          P1 -> P0
        *)
        edestruct (cong_equiv_confluent P1 P2) as [P20 [HP20 HP20']];
        eauto.
        destruct (IHClosure P20) as [P23 [H23 H23']]; auto.
        exists P23; split; auto.
        rewrite <- H23; auto.

      + assert (H0' : Cong.t EquivR P2 P3 \/ Equiv P2 P3).
        { auto. }
        assert (H' : Cong.t EquivR P1 P2 \/ Equiv P1 P2).
        { auto. }
        clear H0 H.
        revert P2 H' H0' IHClosure.
        induction H1; subst; intros ? ? ? IHClosure0.
        - exists P3. split; try reflexivity.
          transitivity P0; auto.
          { destruct H'; auto. apply Cong.CBase; auto. }
          { destruct H0'; auto. apply Cong.CBase; auto. }

        - 
      (*
      P1 -> P2 => P0
      P1 => P4 => P3
      *)
      edestruct (cong_equiv_confluent P1 P2) as [P20 [HP20 HP20']];
        eauto.
      destruct (IHClosure0 P20) as [P23 [H23 H23']]; auto.
        exists P23; split; auto.
        rewrite <- H23; auto.

    * eapply cong_equiv_confluent; eauto.
    * apply IHClosure1 in H1.
      destruct H1 as [P02 [H02 H02']].
      (* P0 ==> P02 *)
      admit.
  Admitted.

  Lemma equiv_confluent : forall P,
      forall P1, Equiv P P1 ->
      forall P2, Equiv P P2 ->

      exists P0,
        Equiv P1 P0 /\
        Equiv P2 P0.
  Proof.
    intros P P1 H1.
    induction H1; intros ? H2.    
    * eapply cong_equiv1_confluent; eauto.
    *
    (* P1 => P2 => P3
             |      |=> P023
              => P02
             |
       P1 => P0
    *)
    destruct (IHClosure1 P0) as [P02 [H02 H02']]; auto.
    destruct (IHClosure2 P02) as [P023 [H023 H023']]; auto.
    exists P023. split; auto.
    rewrite H02'. auto.
  Qed.



(*
  Lemma cong_confluent_l : forall P P1,
    Cong.t EquivR P P1 ->
    forall P2, Equiv P P2 ->
    exists P0, Equiv P1 P0 /\ Equiv P2 P0.
  Proof.
    intros P P1 H.
    induction H; intros ? HP2;
      subst; auto.
    * destruct (IHt1 P1') as [P01 [? ?]]; auto.
      { constructor; auto. }
      destruct (IHt2 P2') as [P02 [? ?]]; auto.
      { constructor; auto. }
      (* P1 -> P1' -> P01
         P2 -> P2' -> P02
         let p2 = P1' in P2' => let p2 = P01 in P02
          ^
         let p2 = P1 in P2   => P0
      *)
      *)

(*
  Lemma equiv_confluent' : forall P P1,
      Equiv P P1 ->
      forall P2, Cong.t EquivR P P2 ->
    
      exists P0,
        Equiv P1 P0 /\
        Equiv P2 P0.
  Proof.
    intros P P1 H1.
    induction H1; intros ? H2.
    * eapply cong_equiv_confluent; eauto.
    * subst. exists P0; split; [constructor; auto | reflexivity].
    * (* P1 =>* P2 =>* P3 
                \
                 ?
                /
         P1 -> P0
      *)
      destruct (IHClosure1 P0) as [P10 [H10 H10']]; auto.
  Abort.
  *)

  (*
  (* Idea: EquivLR P0 P1 P2 will hold if P1 <- P0 -> P2 *)
  Inductive EquivLR : Process.t -> Process.t -> Process.t -> Prop :=
  | Equiv0 : forall P0 P1 P2,
    P0 = P1 -> P0 = P2 ->
    EquivLR P0 P1 P2
  | EquivL : forall P1' P0 P1 P2,
    Cong.t EquivR P1' P1 ->
    EquivLR P0 P1' P2 ->
    EquivLR P0 P1 P2
  | EquivR : forall P2' P0 P1 P2,
    Cong.t EquivR P2' P2 ->
    EquivLR P0 P1 P2' ->
    EquivLR P0 P1 P2.

  Lemma EquivLR_confluence : forall P0 P1 P2,
    EquivLR P0 P1 P2 ->
    exists P0', Equiv P1 P0' /\ Equiv P2 P0'.
  Proof.
    intros ? ? ? H.
    induction H; subst.
    * eexists; split; reflexivity.
    * 

  Lemma EquivL' : forall P1 P1',
    Equiv P1 P1' ->
    forall P2, EquivLR P1' P2 ->
    EquivLR P1 P2.
  Proof.
    intros P1 P1' H.
    induction H; intros ? H2.
    * eapply EquivL; eauto.
    * subst. auto.
    * eapply IHClosure1.
      eapply IHClosure2.
      auto.
  Qed.

  Lemma EquivR' : forall P2 P2',
    Equiv P2 P2' ->
    forall P1, EquivLR P1 P2' ->
    EquivLR P1 P2.
  Proof.
    intros P2 P2' H.
    induction H; intros ? H1.
    * eapply EquivR; eauto.
    * subst. auto.
    * eapply IHClosure1.
      eapply IHClosure2.
      auto.
  Qed.
  Lemma EquivLR_spec : forall P1' P2' P1 P2,
    EquivLR P1' P2' ->
    Equiv P1 P1' ->
    Equiv P2 P2' ->
    EquivLR P1 P2.
  Proof.
    intros.
    eapply EquivL'; eauto.
    eapply EquivR'; eauto.
  Qed.

  Lemma EquivLR_confluent : forall P1 P2,
    EquivLR P1 P2 ->
    exists P0', Equiv P1 P0' /\ Equiv P2 P0'.
  Proof.
    intros ? ? H.
    induction H; subst; auto.
    * exists P2; split; reflexivity.
    * destruct IHEquivLR as [P0' [HP1' HP2]].
      exists P0'. split; auto.
      rewrite <- HP1'.
      constructor; auto.
    * destruct IHEquivLR as [P0' [HP1' HP2]].
      exists P0'. split; auto.
      rewrite <- HP2.
      constructor; auto.
  Qed.


  Lemma Equiv_EquivLR : forall P P1,
    Equiv P P1 ->
    forall P2, Equiv P P2 ->
    EquivLR P1 P2.
  Proof.
    intros P P1 H1.
    induction H1; intros P H2.
    * eapply EquivR'.
    
    revert H. revert P2.
      induction H2; intros ? H1.
      + admit (* lemma *).
      + subst. 
      

  Inductive Equiv' : Process.t -> Process.t -> Prop :=
  | Equiv0 : forall P1 P2, P1 = P2 -> Equiv' P1 P2
  | EquivL : forall P1 P2 P0,
    Cong.t EquivR P0 P1 ->
    Equiv' P1 P2 ->
    Equiv' P0 P2
  .

  #[local] Instance Equiv'_refl : Reflexive Equiv'.
  Proof.
    intros P. apply Equiv0; auto.
  Qed.
  #[local] Instance Equiv'_trans : Transitive Equiv'.
  Proof.
    intros P1 P2 P3 H12. revert P3.
    induction H12; intros ? H23; subst; auto.
    * eapply EquivL; eauto.
  Qed.

  Lemma equiv_equiv' : forall P1 P2,
    Equiv P1 P2 ->
    Equiv' P1 P2.
  Proof.
    intros P1 P2 H.
    induction H; subst.
    + eapply EquivL; eauto.
      reflexivity.
    + reflexivity.
    + rewrite IHClosure1; auto.  
  Qed.

  (*
  Lemma equiv'_confluent1 : forall P P1,
    Equiv' P P1 ->
    forall P2, Cong.t Process.EquivR P P2 ->
    exists P0, Equiv' P1 P0 /\ Equiv' P2 P0.
  Proof.
    intros P P1 H1.
    induction H1; intros ? H2.
    * subst.
      exists P0; split; try reflexivity.
      eapply EquivL; eauto. reflexivity.
    * (*
        P0 -H-> P1 =H1=> P2
        P0 -H2-> P3
       *)
       destruct cong_equiv_confluent 
        with (P := P0) (P1 := P1) (P2 := P3)
        as [P00 [HP0 HP0']];
        eauto.
       exists P00.
       split; apply equiv_equiv'; auto.
       *)

  Lemma equiv'_confluent : forall P P1 P2,
    Equiv' P P1 ->
    Equiv' P P2 ->
    exists P0, Equiv' P1 P0 /\ Equiv' P2 P0.
  Proof.
    intros P P1 P2 H1. revert P2.
    induction H1; intros ? H2.
    * subst; eexists; split; eauto. reflexivity.
    * (*  P0 -H-> P1 -H1->* P2
                              \
                               P20
          P0 -H2->* P3
       *)  
       revert P1 P2 H1 H IHEquiv'.
       induction H2; intros ? ? H1 ? IHEquiv0.
       + subst. exists P3. split; try reflexivity.
         eapply EquivL; eauto.
        + (* P0 -H-> P1 =H2=> P2
             |        \ 
          H0 |        P13
             |  ----^     \
             | /           P134
            \/            / 
             P3   =H1=> P4
        *)
          destruct cong_equiv_confluent
            with (P := P0) (P1 := P1) (P2 := P3)
            as [P13 [HP13 HP13']];
            auto.
          destruct (IHEquiv0 P13) as [P134 [HP134 HP134']]; auto.
          {
            apply equiv_equiv'; auto.
          }


  Lemma equiv_confluent : forall P P1,
      Equiv P P1 ->
      forall P2, Equiv P P2 ->
    
      exists P0,
        Equiv P1 P0 /\
        Equiv P2 P0.
  Proof.
    intros ? ? H1.
    induction H1; intros ? H2.
    * revert P2 H.
      induction H2; intros ? H1.
      + eapply cong_equiv_confluent; eauto.
      + subst. exists P0; split; auto.
        { reflexivity. } 
        constructor; auto.
      + (*
          P1 ==> P2 ==> P3
                  \       \
                  P02 ==> P03
                  /
          P1 ->  P0
         *) 
        edestruct (IHClosure1 P0) as [P20 [H20 H20']]; eauto.
        edestruct (IHClosure2 P20) as [P30 [H30 H30']]; eauto.
      exists P30. split; auto.
      { rewrite H20'. auto. }
    * subst. exists P0. split; auto. reflexivity.
    * (* P1 ==> P2 ==> P3
                 \      \
                  P20 - P30
                 /
         P1 ==> P0 *)
      edestruct (IHClosure1 P0) as [P20 [H20 H20']]; eauto.
      edestruct (IHClosure2 P20) as [P30 [H30 H30']]; eauto.
      exists P30. split; auto.
      { rewrite H20'. auto. }
  Qed.
    
    edestruct (IHClosure2 P3) as [P3_0 [? ?]]; eauto.
      (* P3 == P3_0 == P00 *)
      (* P0 == P1 == P2 == P00 *)
      destruct (IHClosure1 P3_0) as [P00 [? ?]]; eauto.
      {
        rewrite H1_. rewrite H1_0. auto.
      }
      exists P00.
      split.
      + rewrite <- H1_0.
      *)

End Confluence.
