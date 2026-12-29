From Qoreo.Base Require Var Actor ChorEnv.
From Qoreo.Expr Require Expr.
From Qoreo Require Import Choreography.
From Qoreo.Network Require Process Network.
From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.

(*Module Choreography := Choreography.Choreography.*)
(*Module Process := Network.Process.*)
Import Actor.Map.Tactics.

(* A shape records the structure of a type without its local components. *)
Inductive t :=
| Loc : Actor.t -> t
| Unit : t
| Pair : t -> t -> t.


Fixpoint actors (s : t) : Actor.FSet.t :=
  match s with
  | Unit => Actor.FSet.empty
  | Loc A => Actor.FSet.singleton A
  | Pair s1 s2 => Actor.FSet.union (actors s1) (actors s2)
  end.

Module Typ.
  Fixpoint shape (tp : Choreography.Typ.t) : t :=
    match tp with
    | Choreography.Typ.Local A _ => Loc A
    | Choreography.Typ.Unit => Unit
    | Choreography.Typ.Tensor tp1 tp2 =>
        Pair (shape tp1) (shape tp2)
    end.
End Typ.


Module Pattern.


  Fixpoint shape (p : Choreography.Pattern.t) : t :=
    match p with
    | Choreography.Pattern.Loc A _ => Loc A
    | Choreography.Pattern.Unit => Unit
    | Choreography.Pattern.Pair p1 p2 => Pair (shape p1) (shape p2)
    end.

  Fixpoint unit (s : t) : Expr.Pattern.t :=
    match s with
    | Loc _ | Unit => Expr.Pattern.Unit
    | Pair s1 s2 => Expr.Pattern.Pair (unit s1) (unit s2)
    end.



  Inductive WellFormed : Choreography.Pattern.t -> t -> Prop :=
  | WFPLoc : forall A e, WellFormed (Choreography.Pattern.Loc A e) (Loc A)
  | WFPUnit : WellFormed Choreography.Pattern.Unit Unit
  | WFPPair : forall p1 p2 s1 s2,
      WellFormed p1 s1 ->
      WellFormed p2 s2 ->
      WellFormed (Choreography.Pattern.Pair p1 p2) (Pair s1 s2).

  Lemma well_typed_well_formed : forall G D p τ,
    Choreography.Pattern.WellTyped G D p τ ->
    WellFormed p (Typ.shape τ).
  Proof.
    intros ? ? ? ? HWT.
    induction HWT; simpl; try constructor; auto.
  Qed.


  Lemma wf_eq : forall p s,
    WellFormed p s ->
    Pattern.shape p = s.
  Proof.
    intros ? ? HWF.
    induction HWF; simpl; auto.
    rewrite IHHWF1, IHHWF2; auto.
  Qed.


  Lemma wf_actors : forall p s,
    WellFormed p s ->
    Actor.FSet.Equal (Choreography.Pattern.actors p) (actors s).
  Proof.
    intros ? ? HWF.
    induction HWF; simpl; Actor.simplify.
    rewrite IHHWF1, IHHWF2. reflexivity.
  Qed.


  Lemma vars_unit : forall s,
    Var.FSet.Equal (Expr.Pattern.vars (Pattern.unit s)) Var.FSet.empty.
  Proof.
    induction s; simpl; Var.simplify.
    rewrite IHs1, IHs2. intros z. Var.solve.
  Qed.


  Lemma wf_shape : forall p,
    WellFormed p (Pattern.shape p).
  Proof.
    induction p; simpl; constructor; auto.
  Qed.

End Pattern.

Module Process.

  Fixpoint unit (s : t) : Process.t :=
    match s with
    | Loc _ | Unit => Process.Unit
    | Pair s1 s2 => Process.Pair (unit s1) (unit s2)
    end.

  
  Lemma subst_unit : forall s σ,
    Network.Process.Equal
      (Network.Process.subst σ (unit s)) (unit s).
  Proof.
    induction s; intros; simpl; try reflexivity.
    rewrite IHs1, IHs2. reflexivity.
  Qed.


  Lemma let_in_unit_epsilon_ : forall s P,
    Network.Process.Epsilon
      (Network.Process.LetIn (Pattern.unit s) (unit s) P) P.
  Proof.
    induction s; intros P; simpl.
    * apply Process.epsilon_of_R. constructor.
    * apply Process.epsilon_of_R. constructor.
    * rewrite <- (IHs1 P) at 2.
      rewrite <- (IHs2 P) at 2.
      apply Process.epsilon_of_R. constructor.
  Qed.

  Lemma let_in_unit_epsilon : forall p P1 P2 s,
    p = Pattern.unit s ->
    Network.Process.Epsilon P1 (unit s) ->
    Network.Process.Epsilon (Network.Process.LetIn p P1 P2) P2.
  Proof.
    intros ? ? ? ? ? H1; subst.
    rewrite H1.
    apply let_in_unit_epsilon_.
  Qed.

End Process.

Module Choreography.
  Inductive WellFormed : Choreography.t -> t -> Prop :=
  | WFLetIn : forall p C1 C2 s1 s2,
      WellFormed C1 s1 ->
      Pattern.WellFormed p s1 ->
      WellFormed C2 s2 ->
      WellFormed (Choreography.LetIn p C1 C2) s2
  | WFLoc : forall A e, WellFormed (Choreography.Loc A e) (Loc A)
  | WFUnit : WellFormed Choreography.Unit Unit
  | WFPair : forall C1 C2 s1 s2,
      WellFormed C1 s1 ->
      WellFormed C2 s2 ->
      WellFormed (Choreography.Pair C1 C2) (Pair s1 s2)
  | WFSend : forall A e B,
      A <> B ->
      WellFormed (Choreography.Send A e B) (Loc B)
  | WFEPR : forall A B,
      A <> B ->
      WellFormed (Choreography.EPR A B) (Pair (Loc A) (Loc B))
  | WFIf : forall A e C1 C2 s,
      WellFormed C1 s ->
      WellFormed C2 s ->
      WellFormed (Choreography.If A e C1 C2) s.


    
  Lemma well_typed_well_formed : forall G D T C τ,
    Choreography.WellTyped G D T C τ ->
    WellFormed C (Typ.shape τ).
  Proof.
    intros ? ? ? ? ? HWT.
    induction HWT; simpl; try (constructor; auto; fail).
    * inversion H; subst; clear H.
      econstructor; eauto.
      eapply Pattern.well_typed_well_formed; eauto.
  Qed.



  Lemma wf_actors : forall C s,
    WellFormed C s ->
    Actor.FSet.Subset (actors s) (Choreography.Choreography.actors C).
  Proof.
    intros ? ? HWF.
    induction HWF; intros D; simpl; Actor.simplify.
    intros [Hin | Hin].
    * left. apply IHHWF1; auto.
    * right. apply IHHWF2; auto.
  Qed.

  Lemma wf_subst : forall C s,
    WellFormed C s ->
    forall σ,
    WellFormed (Choreography.subst σ C) s.
  Proof.
    intros C s HC.
    induction HC; intros; 
      simpl; auto;
      econstructor; auto.
  Qed.

  Lemma wf_preservation : forall C T cfg l C' T' cfg',
    Choreography.step C T cfg l C' T' cfg' ->
    forall s,
      WellFormed C s ->
      WellFormed C' s.
  Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep;
      intros s HWF; subst;
      inversion HWF; subst; clear HWF;
      auto;
      try (econstructor; eauto; fail).
    * eapply wf_subst; auto.
    * inversion H5; subst; clear H5.
      inversion H7; subst; clear H7.
      econstructor; eauto.
      econstructor; eauto.
    * repeat econstructor; eauto.
    * destruct b; auto. 
  Qed.

  Lemma wf_injective : forall C s1 s2,
    Choreography.WellFormed C s1 ->
    Choreography.WellFormed C s2 ->
    s1 = s2.
  Proof.
    induction C; intros s1 s2 HWF1 HWF2;
      inversion HWF1; subst; clear HWF1;
      inversion HWF2; subst; clear HWF2;
      auto.
    * f_equal.
      apply IHC1; auto.
      apply IHC2; auto.
  Qed.

End Choreography.
