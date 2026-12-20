From Qoreo.Base Require Var Actor ChorEnv.
From Qoreo.Expr Require Expr.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Network Equiv.
From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms.

Module Choreography := Choreography.Choreography.
Module Process := Network.Process.
Import Actor.Map.Tactics.

Module Typ.
  Fixpoint epp (A : Actor.t) (τ : Choreography.Typ.t) : Expr.Typ.t :=
    match τ with
    | Choreography.Typ.Local B τ' =>
        if Actor.eq_dec A B then τ' else Expr.Typ.Unit
    | Choreography.Typ.Unit => Expr.Typ.Unit
    | Choreography.Typ.Tensor τ1 τ2 =>
        Expr.Typ.Tensor (epp A τ1) (epp A τ2)
    end.
End Typ.

Module Pattern.
  Fixpoint epp (A : Actor.t) (pat : Choreography.Pattern.t) :
    Expr.Pattern.t :=
    match pat with
    | Choreography.Pattern.Loc B p =>
        if Actor.eq_dec A B then p else Expr.Pattern.Unit
    | Choreography.Pattern.Unit => Expr.Pattern.Unit
    | Choreography.Pattern.Pair pat1 pat2 =>
        Expr.Pattern.Pair (epp A pat1) (epp A pat2)
    end.

  Lemma WT_epp : forall G D p τ,
    Choreography.Pattern.WellTyped G D p τ ->
    forall A,
      Expr.Pattern.WellTyped
        (ChorEnv.find A G) (ChorEnv.find A D) (epp A p)
        (Typ.epp A τ).
  Proof.
    intros ? ? ? ? HWT.
    induction HWT; intros B; simpl.
    * Actor.Map.Proofs.compare B A; auto.
      constructor.
      + apply H. Actor.simplify.
      + apply H0. Actor.simplify.
    * ChorEnv.specialize_with B.
      constructor; auto.
      + rewrite H. auto with var_db.
      + rewrite H0. auto with var_db.
    * econstructor; eauto.
  Qed.
End Pattern.

Inductive t :=
| Loc : Actor.t -> t
| Unit : t
| Pair : t -> t -> t.

(* A shape records the structure of a type without its local components. *)
Fixpoint unit (s : t) : Process.t :=
  match s with
  | Loc _ | Unit => Process.Ret Expr.Unit
  | Pair s1 s2 => Process.Pair (unit s1) (unit s2)
  end.

Fixpoint unit_pat (s : t) : Expr.Pattern.t :=
  match s with
  | Loc _ | Unit => Expr.Pattern.Unit
  | Pair s1 s2 => Expr.Pattern.Pair (unit_pat s1) (unit_pat s2)
  end.

Fixpoint of_typ (tp : Choreography.Typ.t) : t :=
  match tp with
  | Choreography.Typ.Local A _ => Loc A
  | Choreography.Typ.Unit => Unit
  | Choreography.Typ.Tensor tp1 tp2 =>
      Pair (of_typ tp1) (of_typ tp2)
  end.

Fixpoint of_pat (p : Choreography.Pattern.t) : t :=
  match p with
  | Choreography.Pattern.Loc A _ => Loc A
  | Choreography.Pattern.Unit => Unit
  | Choreography.Pattern.Pair p1 p2 => Pair (of_pat p1) (of_pat p2)
  end.

Lemma well_typed_unit : forall tau G D T s A,
  Var.Map.Empty D ->
  Var.Map.Empty T ->
  s = of_typ tau ->
  ~ Actor.FSet.In A (Choreography.Typ.actors tau) ->
  Process.WellTyped G D T (unit s) (Typ.epp A tau).
Proof.
  induction tau; intros ? ? ? ? ? HD HT ? Hin;
    subst; simpl in *.
  * Actor.simplify. constructor. constructor; auto.
  * constructor. constructor; auto.
  * Actor.simplify.
    econstructor.
    + apply IHtau1; auto with var_db.
    + apply IHtau2; auto with var_db.
    + Var.simplify. auto with var_db.
    + Var.simplify. auto with var_db.
Qed.

Inductive WellFormedPattern : Choreography.Pattern.t -> t -> Prop :=
| WFPLoc : forall A e, WellFormedPattern (Choreography.Pattern.Loc A e) (Loc A)
| WFPUnit : WellFormedPattern Choreography.Pattern.Unit Unit
| WFPPair : forall p1 p2 s1 s2,
    WellFormedPattern p1 s1 ->
    WellFormedPattern p2 s2 ->
    WellFormedPattern (Choreography.Pattern.Pair p1 p2) (Pair s1 s2).

Inductive WellFormedChoreography : Choreography.t -> t -> Prop :=
| WFLetIn : forall p C1 C2 s1 s2,
    WellFormedChoreography C1 s1 ->
    WellFormedPattern p s1 ->
    WellFormedChoreography C2 s2 ->
    WellFormedChoreography (Choreography.LetIn p C1 C2) s2
| WFLoc : forall A e, WellFormedChoreography (Choreography.Loc A e) (Loc A)
| WFUnit : WellFormedChoreography Choreography.Unit Unit
| WFPair : forall C1 C2 s1 s2,
    WellFormedChoreography C1 s1 ->
    WellFormedChoreography C2 s2 ->
    WellFormedChoreography (Choreography.Pair C1 C2) (Pair s1 s2)
| WFSend : forall A e B,
    WellFormedChoreography (Choreography.Send A e B) (Loc B)
| WFEPR : forall A B,
    WellFormedChoreography (Choreography.EPR A B) (Pair (Loc A) (Loc B))
| WFIf : forall A e C1 C2 s,
    WellFormedChoreography C1 s ->
    WellFormedChoreography C2 s ->
    WellFormedChoreography (Choreography.If A e C1 C2) s.

Lemma well_typed_pattern_well_formed : forall G D p τ,
  Choreography.Pattern.WellTyped G D p τ ->
  WellFormedPattern p (of_typ τ).
Proof.
  intros ? ? ? ? HWT.
  induction HWT; simpl; try constructor; auto.
Qed.

Lemma well_typed_choreography_well_formed : forall G D T C τ,
  Choreography.WellTyped G D T C τ ->
  WellFormedChoreography C (of_typ τ).
Proof.
  intros ? ? ? ? ? HWT.
  induction HWT; simpl; try (constructor; auto; fail).
  * inversion H; subst; clear H.
    econstructor; eauto.
    eapply well_typed_pattern_well_formed; eauto.
Qed.

Lemma of_pattern_matches_shape : forall p s,
  WellFormedPattern p s ->
  of_pat p = s.
Proof.
  intros ? ? HWF.
  induction HWF; simpl; auto.
  rewrite IHHWF1, IHHWF2; auto.
Qed.

Fixpoint actors (s : t) : Actor.FSet.t :=
  match s with
  | Unit => Actor.FSet.empty
  | Loc A => Actor.FSet.singleton A
  | Pair s1 s2 => Actor.FSet.union (actors s1) (actors s2)
  end.

Lemma pattern_actors_equal_shape : forall p s,
  WellFormedPattern p s ->
  Actor.FSet.Equal (Choreography.Pattern.actors p) (actors s).
Proof.
  intros ? ? HWF.
  induction HWF; simpl; Actor.simplify.
  rewrite IHHWF1, IHHWF2. reflexivity.
Qed.

Lemma shape_actors_in_choreography : forall C s,
  WellFormedChoreography C s ->
  Actor.FSet.Subset (actors s) (Choreography.Choreography.actors C).
Proof.
  intros ? ? HWF.
  induction HWF; intros D; simpl; Actor.simplify.
  intros [Hin | Hin].
  * left. apply IHHWF1; auto.
  * right. apply IHHWF2; auto.
Qed.

Lemma substitution_preserves_unit_process : forall s σ,
  Network.Process.Equal
    (Network.Process.subst σ (unit s)) (unit s).
Proof.
  induction s; intros; simpl; try reflexivity.
  rewrite IHs1, IHs2. reflexivity.
Qed.

Lemma project_nonparticipant_pattern_to_unit : forall p s A,
  WellFormedPattern p s ->
  ~ Actor.FSet.In A (Choreography.Pattern.actors p) ->
  Pattern.epp A p = unit_pat s.
Proof.
  intros ? ? ? HWF.
  induction HWF; intros Hin; simpl in *; auto.
  * Actor.simplify.
  * Actor.simplify.
    rewrite IHHWF1, IHHWF2; auto.
Qed.

Lemma unit_pattern_has_no_variables : forall s,
  Var.FSet.Equal (Expr.Pattern.vars (unit_pat s)) Var.FSet.empty.
Proof.
  induction s; simpl; Var.simplify.
  rewrite IHs1, IHs2. intros z. Var.solve.
Qed.

Lemma let_in_unit_equiv : forall s P,
  Network.Process.Equiv
    (Network.Process.LetIn (unit_pat s) (unit s) P) P.
Proof.
  induction s; intros P; simpl.
  * apply Equiv.equiv_from_rule. constructor.
  * apply Equiv.equiv_from_rule. constructor.
  * rewrite <- (IHs1 P) at 2.
    rewrite <- (IHs2 P) at 2.
    apply Equiv.equiv_from_rule. constructor.
Qed.

Lemma let_in_unit_equiv_from_body : forall p P1 P2 s,
  p = unit_pat s ->
  Network.Process.Equiv P1 (unit s) ->
  Network.Process.Equiv (Network.Process.LetIn p P1 P2) P2.
Admitted.

Lemma pattern_shape_is_well_formed : forall p,
  WellFormedPattern p (of_pat p).
Proof.
  induction p; simpl; constructor; auto.
Qed.

Lemma well_formed_shape_preserved : forall C T cfg l C' T' cfg',
  Choreography.step C T cfg l C' T' cfg' ->
  forall s,
    WellFormedChoreography C s <->
    WellFormedChoreography C' s.
Admitted.
