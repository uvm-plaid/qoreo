(**
Definition of process language and endpoint projection

Data structures

  - `Insn.t`, `Process.t`, `Network.t`: Definiton of choreographic instructions, processes, and networks respectively
  - `Process.step`, `Network.step` - small-step operational semantics
  - `epp` - Definition of endpoint projection as a function from choreographies and an actor name to a process.
  - `EPP` - Relational definition of endpoint projection
  - `EPP_N` - Relational definition of when a choreography is projected onto an entire network
  - `soundness` - Soundness of EPP; if a choreography can take a step, then so can the projected choreography
  - `completeness` - Completeness of EPP; if a projected choreography can take a step, then so can the unprojected choreography
  - `safety` - Well-typed choreographies project to safe and deadlock-free networks

*)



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

Module Choreography := Choreography.Choreography.

From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Require Import Stdlib.Structures.Equalities.
Import Actor.Map.Tactics.

Module Pattern := Expr.Pattern.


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

Module Process.
    Inductive t : Type :=

    | LetIn : Expr.Pattern.t -> t -> t -> t

    | Ret : Expr.t -> t

    (*| Unit    : t*)
    | Pair    : t -> t -> t
    | Send : Expr.t -> Actor.t -> t
    | Receive : Actor.t -> t
    | EPR : Actor.t -> t
    | SendIf  : Expr.t -> Actor.FSet.t -> t -> t -> t
    | ReceiveIf    : Actor.t -> t -> t -> t
    .

    Fixpoint subst (σ : Var.Map.t Expr.t) (P : t) : t :=
    match P with
    | LetIn p P1 P2 =>
      LetIn p (subst σ P1)
        (subst (Var.Map.setminus (Expr.Pattern.vars p) σ) P2)
    | Ret e => Ret (Expr.Substitution.subst σ e)
    (*| Unit => Unit*)
    | Pair P1 P2 => Pair (subst σ P1) (subst σ P2)
    | Send e B => Send (Expr.Substitution.subst σ e) B
    | Receive B => Receive B
    | EPR B => EPR B
    | SendIf e tgts P1 P2 =>
      SendIf (Expr.Substitution.subst σ e) tgts (subst σ P1) (subst σ P2)
    | ReceiveIf B P1 P2 =>
      ReceiveIf B (subst σ P1) (subst σ P2)
    end.


  
    Inductive Val : t -> Prop :=
    | VRet : forall v, Expr.Val v -> Val (Ret v)
    | VPair :forall v1 v2,
      Val v1 -> Val v2 -> Val (Pair v1 v2)
    .
  
    (* Types *)

    Inductive WellTyped : Var.Map.t Expr.Typ.t -> Var.Map.t Expr.Typ.t -> Var.Map.t nat -> t -> Expr.Typ.t -> Prop :=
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
      WellTyped Γ Δ Θ (Receive B) (Expr.Typ.BANG τ) (* ? *)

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

      WellTyped Γ Δ Θ (ReceiveIf src P1 P2) τ
    .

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
          apply IHHWT1; auto; try reflexivity.
          apply IHHWT2; auto; try reflexivity.
    Qed.


    Global Instance WellTypedProper : Proper (Var.Map.Equal ==> Var.Map.Equal ==> Var.Map.Equal ==> eq ==> eq ==> iff) WellTyped.
    Proof.
      intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?;
        subst.
      split; intros; eapply WellTypedProper'; eauto; symmetry; auto.
    Qed.

    (* EQUIVALENCES *)

  (* Non-symmetric Congruence relation on processes *)
  Inductive Cong (R : t -> t -> Prop) : t -> t -> Prop :=

  (*| BaseSym : forall P1 P2,
    R P2 P1 ->
    Cong R P1 P2
    *)
  
  | CLetIn : forall p1 p2 P1 P1' P2 P2',
    p1 = p2 ->
    Cong R P1 P1' ->
    Cong R P2 P2' ->
    Cong R (LetIn p1 P1 P2)
           (LetIn p2 P1' P2')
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
    Cong R (SendIf e1 tgts1 P1 P0)
           (SendIf e2 tgts2 P1' P0')
  | CReceiveIf : forall A B P1 P1' P0 P0',
    A = B ->
    Cong R P1 P1' ->
    Cong R P0 P0' ->
    Cong R (ReceiveIf A P1 P0)
           (ReceiveIf B P1' P0')

  | BaseCong : forall P1 P1' P2 P2',
    Cong R P1' P1 ->
    R P1 P2 ->
    Cong R P2 P2' ->
    Cong R P1' P2'
. 
  (*
  | TransCong : forall P1 P2 P3,
    Cong R P1 P2 ->
    Cong R P2 P3 ->
    Cong R P1 P3.
    *)


  #[global] Instance CongRefl : forall R, 
    (*Reflexive R ->*)
    Reflexive (Cong R).
  Proof.
    intros R x.
    induction x;
      try constructor; auto.
    reflexivity. 
  Qed.



  #[global] Instance CongTrans : forall R, Transitive (Cong R).
  Proof.
    intros R P1 P2 P3 H12. revert P3.
    induction H12; subst; intros P3' H23; auto.
    * dependent induction H23.
      + constructor; auto.
      + (* H23 = Base *) 
        eapply BaseCong; eauto.
    * dependent induction H23.
      + constructor; auto.
      + (* H23 = Base *) 
        eapply BaseCong; eauto.
    * dependent induction H23.
      + constructor; auto. rewrite H0. auto.
      + (* H23 = Base *) 
        eapply BaseCong; eauto.
    * dependent induction H23.
      + constructor; auto.
      + (* H23 = Base *) 
        eapply BaseCong; eauto.
    * eapply BaseCong; eauto.
  Qed.


  #[global] Instance CongSymm : forall R, 
    Symmetric R -> Symmetric (Cong R).
  Proof.
    intros R Hsym P1 P2 Hcong.
    induction Hcong; subst;
      try (constructor; auto; fail).
    * constructor; auto. symmetry. auto.
    * apply Hsym in H. 
      eapply BaseCong; eauto.
  Qed.

  (*
  #[global] Instance CongProper : forall R,
    Proper (Cong R ==> Cong R ==> iff) (Cong R).
  Proof.
    intros R P1 P1' HP1 P2 P2' HP2.
    split.
    * intros HP12. transitivity P2; auto.
      rewrite <- HP1.
  Admitted.
  *)


  Inductive EqualR : t -> t -> Prop := .
  #[global] Instance EqualRSym : Symmetric EqualR.
  Proof. intros P1 P2 Heq. inversion Heq. Qed.

  Definition Equal : t -> t -> Prop := Cong EqualR.
  
  Inductive EquivR : t -> t -> Prop :=
  | LetUnit : forall P,
    EquivR (LetIn Expr.Pattern.Unit (Ret Expr.Unit) P)
          P
  | LetPair : forall p1 p2 P1 P2 P,
    EquivR (LetIn (Expr.Pattern.Pair p1 p2) (Pair P1 P2) P)
          (LetIn p1 P1 (LetIn p2 P2 P))
  | PairR : forall e1 e2,
    EquivR (Pair (Ret e1) (Ret e2))
           (Ret (Expr.Pair e1 e2))
  .
  Definition Equiv := Cong EquivR.

  (*
  #[global] Instance EquivRProper : Proper (eq ==> eq ==> iff) EquivR.
  Proof.
    intros ? ? ? ? ? ?. subst. reflexivity.
  Qed.
  *)

    (* TODO: move these instances to the relevant places *)
  #[global] Instance expr_substProper : Proper (Var.Map.Equal ==> eq ==> eq) Expr.Substitution.subst.
  Admitted.

  #[global] Instance substProper : Proper (Var.Map.Equal ==> Equal ==> Equal) subst.
  Proof.
    intros σ1 σ2 Hσ P1 P2 HP; subst.
    revert σ1 σ2 Hσ.
    induction HP; subst; intros ? ? Hσ; simpl; auto;
      try rewrite Hσ; try reflexivity.
    * constructor; auto.
      { apply IHHP1; auto. }
      { apply IHHP2; auto. rewrite Hσ. reflexivity. }
    * constructor; auto.
      { apply IHHP1; auto. }
      { apply IHHP2; auto. }
    * constructor; auto.
      { rewrite Hσ; auto. }
      { apply IHHP1; auto. }
      { apply IHHP2; auto. }
    * constructor; auto.
      { apply IHHP1; auto. }
      { apply IHHP2; auto. }
    * inversion H.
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


    (* Semantics *)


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

End Process.

Module Network.
    Definition t := Actor.Map.t (Process.t).

    Inductive step :    Network.t -> ChorEnv.t nat -> Config.t ->
                        Choreography.Label.t ->
                        Network.t -> ChorEnv.t nat -> Config.t -> Prop :=

    | Internal : forall P refsA' P' N refs cfg A N' refs' cfg',
      Actor.Map.MapsTo A P N ->
      Process.step P 
                   (Label.Internal (ChorEnv.find A refs) cfg refsA' cfg')
                   P' ->
      Actor.Map.Equal N' (Actor.Map.add A P' N) ->
      ChorEnv.Equal refs' (Actor.Map.add A refsA' refs) ->
      step  N refs cfg
            (Choreography.Label.Loc A)
            N' refs' cfg'


    | Send : forall PA PA' PB PB' N refs refs' cfg cfg' (A B : Actor.t) v N',

      Actor.Map.MapsTo A PA N ->
      Actor.Map.MapsTo B PB N ->

      Expr.Val v ->
      Process.step PA (Label.Send v B) PA' ->
      Process.step PB (Label.Receive A v) PB' ->


      Actor.Map.Equal N' (Actor.Map.add A PA' (Actor.Map.add B PB' N)) ->
      ChorEnv.Equal refs' refs ->
      cfg' = cfg ->
      
      step N refs cfg (Choreography.Label.Send A v B) N' refs' cfg'

    | EPR : forall refs0 PA PA' PB PB' qA qB N refs cfg A B N' refs' cfg',
      
      A <> B -> 

      Actor.Map.MapsTo A PA N ->
      Actor.Map.MapsTo B PB N ->

      ChorEnv.epr A B refs cfg = (qA, qB, refs0, cfg') ->
      
      Process.step PA (Label.EPR B qA) PA' ->
      Process.step PB (Label.EPR A qB) PB' ->
      
      Actor.Map.Equal N' 
        (Actor.Map.add A PA' (Actor.Map.add B PB' N)) ->

      ChorEnv.Equal refs' refs0 ->

      step N refs cfg (Choreography.Label.EPR A B) N' refs' cfg'

    | If : forall PA PA' N refs refs' cfg cfg' A b Bs N',

      ~ Actor.FSet.In A Bs ->

      Actor.Map.MapsTo A PA N ->
      Process.step PA (Label.SendIf b Bs) PA' ->
      Actor.Map.MapsTo A PA' N' ->

      (* Is it a problem that all of these receives need to happen "at once"?
        Joe votes for: let's just do this anyway. *)
      (forall B,
        Actor.FSet.In B Bs ->
        exists PB PB',
          Actor.Map.MapsTo B PB N 
          /\
          Process.step PB (Label.ReceiveIf b A) PB'
          /\
          Actor.Map.MapsTo B PB' N'
      ) ->


      (forall A0, A <> A0 ->
        ~ Actor.FSet.In A0 Bs ->
        Actor.Map.find A0 N' = Actor.Map.find A0 N
        ) ->

      ChorEnv.Equal refs' refs ->
      cfg' = cfg ->
  
      step N refs cfg (Choreography.Label.If A b Bs) N' refs' cfg'
    .



    Record WF (Actors : Actor.FSet.t) (N : Network.t) :=
        {
            wf_domain : forall A, Actor.FSet.In A Actors <-> Actor.Map.In A N;
        }.

  Lemma stepProper' : forall N Theta cfg l N' Theta' cfg',
    step N Theta cfg l N' Theta' cfg' ->
    forall N0 N0' Theta0 Theta0',
    Actor.Map.Equal N N0 ->
    Actor.Map.Equal N' N0' ->
    ChorEnv.Equal Theta Theta0 ->
    ChorEnv.Equal Theta' Theta0' ->
    step N0 Theta0 cfg l N0' Theta0' cfg'.
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep; intros N0 N0' Theta0 Theta0' HN HN' HTheta HTheta';
      subst.
    * 
      try (rewrite HTheta in *; clear refs HTheta);
      try (rewrite HTheta' in *; clear refs' HTheta');
      try (rewrite HN in *; clear N HN);
      try (rewrite HN' in *; clear N' HN').
      econstructor; eauto.
    * try (rewrite HTheta in *; clear refs HTheta);
      try (rewrite HTheta' in *; clear refs' HTheta');
      try (rewrite HN in *; clear N HN);
      try (rewrite HN' in *; clear N' HN').
      econstructor; eauto.
    * try (rewrite HTheta in *);
      try (rewrite HTheta' in *);
      try (rewrite HN in *);
      try (rewrite HN' in *).
      unfold ChorEnv.epr in *.
      destruct (Config.epr_cfg cfg) as [[q1 q2] cfg0']
          eqn:Hcfg.
        inversion H2; subst; clear H2.
      econstructor;
        [auto | eauto | eauto | | eauto | eauto | eauto | ].
      {
        unfold ChorEnv.epr in *.
        rewrite Hcfg.
        reflexivity.
      }
      {
        rewrite <- HTheta. auto.
      }

    * try (rewrite HTheta in *);
      try (rewrite HTheta' in *);
      try (rewrite HN in *);
      try (rewrite HN' in *).
      econstructor; eauto.
      2:{
        intros A0 ? ?.
        rewrite <- HN, <- HN'.
        auto.
      }
      {
        intros B HB.
        specialize (H3 B HB).
        destruct H3 as [PB [PB' [H3 [HBstep H3']]]].
        exists PB, PB'.
        rewrite <- HN, <- HN'.
        repeat split; auto.
      }
  Qed.

  Global Instance stepProper : Proper (Actor.Map.Equal ==> ChorEnv.Equal ==> eq ==> eq ==> Actor.Map.Equal ==> ChorEnv.Equal ==> eq ==> iff) step.
  Proof.
    intros N1 N2 HN refs1 refs2 Hrefs ? cfg ? ? l ? N1' N2' HN' refs1' refs2' Hrefs' ? cfg' ?;
      subst.
    split; intros Hstep;
    eapply stepProper'; eauto; symmetry; auto.
  Qed.
End Network.




(*
Lemma epp_WellTyped_None : forall G D T C τ A,
  Choreography.WellTyped G D T C τ ->
  epp A C = None ->
  Typ.epp A τ = None.
Proof.
  intros G D T C τ A HWT.
  induction HWT; intros Hepp; simpl in *; auto.
  * admit (* let in *).
  * Actor.Map.Tactics.compare A A0; auto; try discriminate.
  * (* Tensor *)
    destruct (epp A C1) as [P1 | ] eqn:HP1.
    { exfalso. destruct (epp A C2); discriminate. }
    destruct (epp A C2) as [P2 | ] eqn:HP2.
    { exfalso. discriminate. }
    rewrite IHHWT1, IHHWT2; auto.

  * Actor.Map.Tactics.compare A A0; try discriminate. 
    Actor.Map.Tactics.compare A B; auto; try discriminate.
    
  * Actor.Map.Tactics.compare A A0; try discriminate. 
    Actor.Map.Tactics.compare A B; auto; try discriminate.

  * Actor.Map.Tactics.compare A A0; try discriminate. 
    destruct (Actor.Map.FSetProofs.in_dec A
                (Actor.FSet.union (Choreography.actors C1) (Choreography.actors C2)))
      as [? | Hin];
      try discriminate.
    apply IHHWT1.
    (* true --- if A ∉ \domain(C1) then epp A C1 = None *)
    admit.

Admitted.
*)






(*
Inductive EPP : list Actor.t -> Choreography.t -> Network.t -> Prop :=
| epp_empty : forall C, EPP [] C (Actor.Map.empty _)
| epp_cons : forall A Actors C P N,
    epp A C = Some P ->
    EPP Actors C N ->
    EPP (A::Actors) C (Actor.Map.add A P N).
*)

(*
Print Choreography.t.
Inductive EPP : Actor.t -> Choreography.t -> Process.t -> Prop :=
| EPP_nil : forall A, EPP A Choreography.Empty Process.Empty

| EPP_send : forall D A C P B e y,
    D = A ->
    D <> B ->
    EPP D C P ->
    EPP D
      (Choreography.Do (Choreography.Insn.Send A e B y) C) 
      (Process.Do (Insn.Send e B) P)
| EPP_receive : forall D B C P A e y,
    D = B ->
    D <> A ->
    EPP D C P ->
    EPP D
      (Choreography.Do (Choreography.Insn.Send A e B y) C)
      (Process.Do (Insn.Receive y A) P)

| EPP_EPR_1 : forall D A B x y C P,
    D = A ->
    D <> B ->
    EPP D C P ->
    EPP D
      (Choreography.Do (Choreography.Insn.EPR A x B y) C)
      (Process.Do (Insn.EPR x B) P)
| EPP_EPR_2 : forall D A B x y C P,
    D <> A ->
    D = B ->
    EPP D C P ->
    EPP D
      (Choreography.Do (Choreography.Insn.EPR A x B y) C)
      (Process.Do (Insn.EPR y A) P)

| EPP_Let : forall D A x e C P,
    D = A ->
    EPP D C P ->
    EPP D
      (Choreography.Do (Choreography.Insn.Let A x e) C)
      (Process.Do (Insn.Let x e) P)

| EPP_LetBang : forall D A x e C P,
    D = A ->
    EPP D C P ->
    EPP D
      (Choreography.Do (Choreography.Insn.LetBang A x e) C)
      (Process.Do (Insn.LetBang x e) P)

| EPP_LetPair : forall D A x1 x2 e C P,
    D = A ->
    EPP D C P ->
    EPP D
      (Choreography.Do (Choreography.Insn.LetPair A x1 x2 e) C)
      (Process.Do (Insn.LetPair x1 x2 e) P)

| EPP_disjoint : forall A I C P,
  ~ Actor.FSet.In A (Choreography.Insn.actors I) ->
  EPP A C P ->
  EPP A (Choreography.Do I C) P

(* TODO: EPP_if *)

.
*)


(*
Definition eppI (D : Actor.t) (I : Choreography.Insn.t) :=
  match I with
  | Choreography.Insn.Send A v B x =>
    if Actor.eq_dec D A then [Insn.Send v B]
    else if Actor.eq_dec D B then [Insn.Receive x A]
    else []
  | Choreography.Insn.EPR A x B y =>
    if Actor.eq_dec D A then [Insn.EPR x B]
    else if Actor.eq_dec D B then [Insn.EPR y A]
    else []
  | Choreography.Insn.Let A x e =>
    if Actor.eq_dec D A then [Insn.Let x e]
    else []
  | Choreography.Insn.LetBang A x e =>
    if Actor.eq_dec D A then [Insn.LetBang x e]
    else []
  | Choreography.Insn.LetPair A x1 x2 e =>
    if Actor.eq_dec D A then [Insn.LetPair x1 x2 e]
    else []
  end.
  *)
