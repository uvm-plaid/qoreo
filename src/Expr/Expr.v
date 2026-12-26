(**
  Definition of the local quantum expression language

  Data structures:

  - `Expr.t` - Qoreo AST
  - `Expr.step` - small-step operational semantics
  - `Expr.Typ.t` - Qoreo types
  - `Expr.WellTyped` - typing relation

  *)

From Stdlib Require Import FSets.FMapList FSets.FSetList FSets.FMapFacts OrderedType OrderedTypeEx.
From QuantumLib Require Import Matrix Pad Quantum.
From Qoreo.Base Require Var Config.
Import Config.
Import Var.Map.Tactics.



Module Typ.
(**********)
(** Types *)
(**********)

  Inductive t :=
  | BIT | QUBIT
  | Unit : t
  | Tensor : t -> t -> t
  | Lolli : t -> t -> t
  | BANG : t -> t.

  Definition type_of_unitary (U : Unitary.t) : t :=
  match U with
  | Unitary.CNOT | Unitary.CS | Unitary.CT | Unitary.CSdag | Unitary.CTdag | Unitary.CRZ _ => Tensor QUBIT QUBIT
  | _ => QUBIT
  end.

  Fixpoint eqb (t1 t2 : t) : bool :=
    match t1,t2 with
    | BIT, BIT | QUBIT, QUBIT | Unit, Unit => true
    | BANG t, BANG t' => eqb t t'
    | Tensor t1 t2, Tensor t1' t2'
    | Lolli t1 t2, Lolli t1' t2' =>
        eqb t1 t1' && eqb t2 t2'
    | _,_ => false
    end.
End Typ.
Export Typ.

Module Pattern.
  Inductive t :=
  | Var : Var.t -> t
  | Bang : Var.t -> t
  | Unit : t
  | Pair : t -> t -> t.

  Fixpoint vars (p : Pattern.t) : Var.FSet.t :=
    match p with
    | Var y | Bang y => Var.FSet.singleton y
    | Unit => Var.FSet.empty
    | Pair p1 p2 => Var.FSet.union (vars p1) (vars p2)
    end.

  Inductive WellTyped : Var.Map.t Expr.Typ.t -> Var.Map.t Expr.Typ.t -> t -> Expr.Typ.t -> Prop :=

  | WTVar : forall Γ Δ x τ,
    Var.Map.Empty Γ ->
    Var.Map.Singleton x τ Δ ->
    WellTyped Γ Δ (Var x) τ

  | WTBang : forall Γ Δ x τ,
    Var.Map.Singleton x τ Γ ->
    Var.Map.Empty Δ ->
    WellTyped Γ Δ (Bang x) (Expr.Typ.BANG τ)

  | WTUnit : forall Γ Δ,
    Var.Map.Empty Γ ->
    Var.Map.Empty Δ ->
    WellTyped Γ Δ Unit Expr.Typ.Unit

  | WTPair : forall Γ1 Γ2 Δ1 Δ2 Γ Δ p1 p2 τ1 τ2,
    WellTyped Γ1 Δ1 p1 τ1 ->
    WellTyped Γ2 Δ2 p2 τ2 ->
    Var.Map.Partition Γ Γ1 Γ2 ->
    Var.Map.Partition Δ Δ1 Δ2 ->
    WellTyped Γ Δ (Pair p1 p2) (Expr.Typ.Tensor τ1 τ2)
  .

  (* The following judgment, Adds Γ Δ p τ Γ' Δ',
    adds the variables in p of type τ to Γ;Δ will result in Γ';Δ'
  *)
  Inductive Extends Γ Δ p τ Γ' Δ' : Prop :=
  | Extend :  forall Γ0 Δ0,
    WellTyped Γ0 Δ0 p τ ->
    (* It's okay for the variables in Γ0 or Δ0 to occur in Γ; they will just be shadowed. It's not okay for any of the variables to occur in Δ. *)
    (* Add Δ0 to Δ *)
    Var.Map.Partition Δ' Δ Δ0 ->
    (* Add Γ0 to Γ⧵Δ0 *)
    Var.Map.Equal Γ' (Var.Map.concat Γ0 (Var.Map.setminus (Var.Map.domain Δ0) Γ)) ->
    Extends Γ Δ p τ Γ' Δ'.

(* TODO: move to Base *)
#[global] Hint Rewrite Var.Map.Proofs.domain_In : var_db.

  Lemma domain_empty : forall X,
    Var.FSet.Equal (Var.Map.domain (Var.Map.empty X)) Var.FSet.empty.
  Proof.
    intros.
    rewrite Var.Map.Proofs.domain_Empty; auto with var_db.
    reflexivity.
  Qed.
  #[global] Hint Rewrite domain_empty.

  Lemma WT_pattern_vars : forall Γ Δ p τ,
    Expr.Pattern.WellTyped Γ Δ p τ ->
    Var.FSet.Equal
      (Expr.Pattern.vars p)
      (Var.FSet.union (Var.Map.domain Γ) (Var.Map.domain Δ)).
  Proof.
    intros ? ? ? ? HWT.
    induction HWT; simpl; Var.simplify.
    
    + intros z. Var.simplify.
    + intros z. Var.simplify. 
    + intros z. Var.simplify.
      rewrite Var.Map.FSetProperties.empty_iff.
      tauto.
    + intros z.
      rewrite IHHWT1.
      rewrite IHHWT2.
      Var.simplify.
      Var.Map.Tactics.reflect_partition.
      Var.simplify.
  Qed.

End Pattern.

Open Scope qoreo.

Inductive t :=
| Var : Var.t -> t
| LetIn : Pattern.t -> t -> t -> t
| Bang : t -> t
| Bit : bool -> t
| If : t -> t -> t -> t
| Unit : t
| Pair : t -> t -> t
| Meas : t -> t
| QRef : Var.t -> t
| New : t -> t
| Unitary : Unitary.t -> t -> t
| Lambda : Var.t -> Typ.t -> t -> t
| Fix : Var.t -> Var.t -> Typ.t (* input type *) -> Typ.t (* return type *) -> t -> t
| App : t -> t -> t
.


Inductive Val : t -> Prop :=
| QRefVal : forall q,
  Val (QRef q)
| BangVal : forall e,
  Val (Bang e)
| BitVal  : forall b,
  Val (Bit b)
| UnitVal : Val Unit
| PairVal : forall v1 v2,
  Val v1 -> Val v2 ->
  Val (Pair v1 v2)
| LambdaVal : forall x tp e,
  Val (Lambda x tp e)
| FixVal    : forall f x alpha beta e,
  Val (Fix f x alpha beta e)
.
#[global] Hint Constructors Val : var_db.


(* Return the set of variables that occur (anywhere, not necessarily free) in the expression *)
Fixpoint vars (e : t) : Var.FSet.t :=
  match e with
  | Var x | QRef x => Var.FSet.singleton x 

  | LetIn p e1 e2 =>
    Var.FSet.union (vars e1) (Var.FSet.union (Pattern.vars p) (vars e2))

  | Bit _ | Unit => Var.FSet.empty
  | Bang e | Meas e | New e | Unitary _ e =>
    vars e
  | Pair e1 e2 | App e1 e2 =>
    Var.FSet.union (vars e1) (vars e2)
  | If e0 e1 e2 =>
    Var.FSet.union (vars e0) (Var.FSet.union (vars e1) (vars e2))
  
  | Lambda x _ e' => Var.FSet.add x (vars e')
  | Fix f x _ _ e' => Var.FSet.add f (Var.FSet.add x (vars e'))
  
  end.


(**************************)
(** Operational Semantics *)
(**************************)

(*
Inductive Fresh x : Expr.t -> Prop :=
| FVar : forall y, ~ Var.V.eq x y -> Fresh x (Var y)
| FLetIn : forall y e1 e2,
  Fresh x e1 ->
  ~ Var.V.eq x y ->
  Fresh x e2 ->
  Fresh x (LetIn y e1 e2)
| FBang : forall e, Fresh x e -> Fresh x (Bang e)
| FLetBang : forall y e1 e2,
  Fresh x e1 ->
  ~ Var.V.eq x y ->
  Fresh x e2 ->
  Fresh x (LetBang y e1 e2)
| FBit : forall b, Fresh x (Bit b)
| FIf : forall e e1 e2,
  Fresh x e -> Fresh x e1 -> Fresh x e2 ->
  Fresh x (If e e1 e2)
| FUnit : Fresh x Unit
| FLetUnit : forall e1 e2,
  Fresh x e1 -> Fresh x e2 ->
  Fresh x (LetUnit e1 e2)
| FPair : forall e1 e2,
  Fresh x e1 -> Fresh x e2 ->
  Fresh x (Pair e1 e2)
| FLetPair : forall y1 y2 e1 e2,
  Fresh x e1 ->
  ~ Var.V.eq x y1 ->
  ~ Var.V.eq x y2 ->
  Fresh x e2 ->
  Fresh x (LetPair y1 y2 e1 e2)
| FMeas : forall e, Fresh x e -> Fresh x (Meas e)
| FQRef : forall q, Fresh x (QRef q)
| FNew : forall e, Fresh x e -> Fresh x (New e)
| FUnitary : forall u e, Fresh x e -> Fresh x (Unitary u e)
| FLambda : forall y alpha e,
  ~ Var.V.eq x y ->
  Fresh x e ->
  Fresh x (Lambda y alpha e)
| FFix : forall f y alpha beta e,
  ~ Var.V.eq x f ->
  ~ Var.V.eq x y ->
  Fresh x e ->
  Fresh x (Fix f y alpha beta e)
| FApp : forall e1 e2,
  Fresh x e1 -> Fresh x e2 ->
  Fresh x (App e1 e2)
.
*)

(* This module could be moved to Var or Map modules *)
Module Substitution.
  (* A substitution is a map from variables to types *)

  Fixpoint subst (σ : Var.Map.t Expr.t) (e : Expr.t) :=
    match e with
    | Var y => match Var.Map.find y σ with
               | Some v => v
               | None   => Var y
               end
    | LetIn p e1 e2 =>
      LetIn p (subst σ e1)
        (subst (Var.Map.setminus (Pattern.vars p) σ) e2)
    | Bang e => Bang (subst σ e)
    | Bit b => Bit b
    | If e e1 e2 => If (subst σ e) (subst σ e1) (subst σ e2)
    | Unit => Unit
    | Pair e1 e2 => Pair (subst σ e1) (subst σ e2)
    | Meas e => Meas (subst σ e)
    | QRef q => QRef q
    | New e => New (subst σ e)
    | Unitary u e => Unitary u (subst σ e)
    | Lambda y alpha e =>
      Lambda y alpha 
        (subst (Var.Map.remove y σ) e)
    | Fix g y alpha beta e =>
      Fix g y alpha beta
        (subst (Var.Map.remove g (Var.Map.remove y σ)) e)
    | App e1 e2 => App (subst σ e1) (subst σ e2)
    end.


  Fixpoint of_pattern p v : Var.Map.t Expr.t :=
    match p, v with
    | Pattern.Var x, _ => Var.Map.singleton x v
    | Pattern.Bang x, Bang e => Var.Map.singleton x e
    | Pattern.Unit, _ => @Var.Map.empty _
    | Pattern.Pair p1 p2, Pair v1 v2 =>
      Var.Map.concat (of_pattern p1 v1) (of_pattern p2 v2)
    | _, _ => @Var.Map.empty _
    end.

    #[global] Instance subst_Proper :
      Proper (Var.Map.Equal ==> eq ==> eq) subst.
    Proof.
      intros σ1 σ2 Hσ ? e ?; subst.
      revert σ1 σ2 Hσ.
      induction e; intros ? ? Hσ;
        simpl; auto;
        try erewrite IHe1; eauto;
        try erewrite IHe2; eauto;
        try erewrite IHe3; eauto;
        try erewrite IHe; eauto.
      * rewrite Hσ. auto.
      * rewrite Hσ. reflexivity.
      * rewrite Hσ. reflexivity.
      * rewrite Hσ. reflexivity.
    Qed.
    
    Lemma expr_subst_Empty : forall e σ,
      Var.Map.Empty σ ->
      Expr.Substitution.subst σ e = e.
    Proof.
      induction e; intros σ Hσ;
        simpl; auto;
        try (Var.simplify; fail);
        try (
          try rewrite IHe1; auto;
          try rewrite IHe2; auto;
          try rewrite IHe3; auto;
          try rewrite IHe; auto;
          Var.simplify;
          fail
        ).
    Qed.

End Substitution.



(* Assume x is fresh in e, and v is closed *)
Definition subst x v e :=
  Substitution.subst (Var.Map.singleton x v) e.


Inductive step : Expr.t -> Var.Map.t nat -> Config.t -> Expr.t -> Var.Map.t nat -> Config.t -> Prop :=

(* Let *)
| LetC :
  forall p e1 e2 refs cfg e1' refs' cfg',
  
  step e1 refs cfg e1' refs' cfg' ->
  step (LetIn p e1 e2) refs cfg (LetIn p e1' e2) refs' cfg'

| LetB : forall p v1 e2 refs cfg e2' refs',
  Val v1 ->
  e2' = Substitution.subst (Substitution.of_pattern p v1) e2 ->
  Var.Map.Equal refs' refs ->
  step (LetIn p v1 e2) refs cfg e2' refs' cfg

(* If *)
| IfC : forall e1 e2 e3 refs cfg e1' refs' cfg',
  step e1 refs cfg e1' refs' cfg' ->

  step (If e1  e2 e3) refs cfg
       (If e1' e2 e3) refs' cfg'
  

| IfB : forall (b : bool) e2 e3 refs cfg e' refs',

  (e' = if b then e2 else e3) ->
  Var.Map.Equal refs refs' ->
  
  step (If (Bit b) e2 e3) refs cfg
       e' refs' cfg

(* Pair *)
| PairC1 : forall e1 e2 refs cfg e1' refs' cfg',
  step e1 refs cfg e1' refs' cfg' ->

  step (Pair e1 e2) refs cfg (Pair e1' e2) refs' cfg'

| PairC2 : forall e1 e2 refs cfg e2' refs' cfg',

  Val e1 ->
  step e2 refs cfg e2' refs' cfg' ->

  step (Pair e1 e2) refs cfg (Pair e1 e2') refs' cfg'

| AppC1 : forall e1 e2 refs cfg e1' refs' cfg',

  step e1 refs cfg e1' refs' cfg' ->

  step (App e1 e2) refs cfg
        (App e1' e2) refs' cfg'

| AppC2 : forall e1 e2 refs cfg e2' refs' cfg',

  Val e1 ->
  step e2 refs cfg e2' refs' cfg' ->

  step (App e1 e2) refs cfg
        (App e1 e2') refs' cfg'

| AppB : forall x α e v refs cfg e' refs',

  Val v ->
  e' = subst x v e ->
  Var.Map.Equal refs refs' ->

  step (App (Lambda x α e) v) refs cfg
        e' refs' cfg

| AppFixB : forall f x α β e e0 refs cfg e' refs',

  e' = subst x e0 (subst f (Fix f x α β e) e) ->
  Var.Map.Equal refs refs' ->

  step (App (Fix f x α β e) (Bang e0)) refs cfg e' refs' cfg

(* New *)
| NewC : forall e refs cfg e' refs' cfg',

  step e refs cfg e' refs' cfg' ->

  step (New e) refs cfg (New e') refs' cfg'

| NewB : forall refs0 b refs cfg x refs' cfg',

  (x, refs0, cfg') = Config.new b refs cfg ->
  Var.Map.Equal refs0 refs' ->

  step (New (Bit b)) refs cfg
        (QRef x) refs' cfg'

(* Meas *)
| MeasC : forall e refs cfg e' refs' cfg',

  step e refs cfg e' refs' cfg' ->

  step (Meas e)  refs  cfg
       (Meas e') refs' cfg'

| MeasB : forall refs0 b x refs cfg refs' cfg',
  Var.Map.In x refs ->
  (refs0, cfg') = Config.measure b x refs cfg ->
  Var.Map.Equal refs0 refs' ->

  step (Meas (QRef x)) refs cfg (Bang (Bit b)) refs' cfg'


(* Unitary *)
| UnitaryC : forall u e refs cfg e' refs' cfg',

  step e refs cfg e' refs' cfg' ->

  step (Unitary u e) refs cfg
       (Unitary u e') refs' cfg'

| UnitaryB1 : forall g q refs refs' cfg cfg',
  Var.Map.In q refs ->
  cfg' = Config.apply_gate g [q] refs cfg ->
  Var.Map.Equal refs refs' ->

  step (Unitary g (QRef q)) refs cfg
       (QRef q) refs' cfg'

| UnitaryB2 : forall g q1 q2 refs refs' cfg cfg',
  Var.Map.In q1 refs ->
  Var.Map.In q2 refs ->
  q1 <> q2 ->
  cfg' = Config.apply_gate g [q1;q2] refs cfg ->
  Var.Map.Equal refs refs' ->

  step (Unitary g (Pair (QRef q1) (QRef q2))) refs cfg
       (Pair (QRef q1) (QRef q2)) refs' cfg'
.



(* Typing judgment: Γ; Δ; Θ ⊢ t : τ 
 *  Γ : a finite map of non-linear variables to types
 *  Δ : a finite map of linear variables to types
 *  Θ : a finite map of qref variables to natural number indices
 *)
Inductive WellTyped : Var.Map.t Typ.t -> Var.Map.t Typ.t -> Var.Map.t nat -> Expr.t -> Typ.t -> Prop :=

| WTQVar : forall Γ Δ Θ x τ,
  ~ Var.Map.In x Γ ->
  Var.Map.Singleton x τ Δ ->
  Var.Map.Empty Θ ->
  WellTyped Γ Δ Θ (Var x) τ

| WTCVar : forall Γ Δ Θ x τ,
  Var.Map.Empty Δ ->
  Var.Map.Empty Θ ->
  Var.Map.MapsTo x τ Γ ->
  WellTyped Γ Δ Θ (Var x) τ

| WTLetIn : forall Δ1 Δ2 Δ2' Γ' Θ1 Θ2 τ Γ Δ Θ p e1 e2 τ',
  WellTyped Γ Δ1 Θ1 e1 τ ->

  Pattern.Extends Γ Δ2 p τ Γ' Δ2' ->
  WellTyped Γ' Δ2' Θ2 e2 τ' ->
  
  Var.Map.Partition Δ Δ1 Δ2 ->
  Var.Map.Partition Θ Θ1 Θ2 ->

  WellTyped Γ Δ Θ (LetIn p e1 e2) τ'

| WTBang : forall Γ Δ Θ e τ,
  WellTyped Γ Δ Θ e τ ->

  Var.Map.Empty Δ ->
  Var.Map.Empty Θ ->

  WellTyped Γ Δ Θ (Bang e) (BANG τ)

| WTBit : forall Γ Δ Θ b,
  Var.Map.Empty Δ ->
  Var.Map.Empty Θ ->
  WellTyped Γ Δ Θ (Bit b) BIT

| WTIf : forall Δ1 Δ2 Θ1 Θ2 Γ Δ Θ e eT eF τ,

  WellTyped Γ Δ1 Θ1 e BIT ->
  WellTyped Γ Δ2 Θ2 eT τ ->
  WellTyped Γ Δ2 Θ2 eF τ ->

  Var.Map.Partition Δ Δ1 Δ2 ->
  Var.Map.Partition Θ Θ1 Θ2 ->

  WellTyped Γ Δ Θ (If e eT eF) τ

| WTUnit : forall Γ Δ Θ,
  Var.Map.Empty Δ ->
  Var.Map.Empty Θ ->
  WellTyped Γ Δ Θ Unit Typ.Unit

| WTPair : forall Δ1 Δ2 Θ1 Θ2 Γ Δ Θ e1 e2 τ1 τ2,
  WellTyped Γ Δ1 Θ1 e1 τ1 ->
  WellTyped Γ Δ2 Θ2 e2 τ2 ->

  Var.Map.Partition Δ Δ1 Δ2 ->
  Var.Map.Partition Θ Θ1 Θ2 ->

  WellTyped Γ Δ Θ (Pair e1 e2) (Tensor τ1 τ2)

| WTMeas : forall Γ Δ Θ e,
  WellTyped Γ Δ Θ e QUBIT ->
  WellTyped Γ Δ Θ (Meas e) (BANG BIT)

| WTQRef : forall Γ Δ Θ q idx,

  Var.Map.Empty Δ ->
  Var.Map.Singleton q idx Θ ->

  WellTyped Γ Δ Θ (QRef q) QUBIT

| WTNew : forall Γ Δ Θ e,
  WellTyped Γ Δ Θ e BIT ->
  WellTyped Γ Δ Θ (New e) QUBIT

| WTUnitary : forall Γ Δ Θ U e τ,
  type_of_unitary U = τ ->
  WellTyped Γ Δ Θ e τ ->
  WellTyped Γ Δ Θ (Unitary U e) τ

| WTLambda : forall Γ Δ Θ x e τ1 τ2,
  ~ Var.Map.In x Δ ->
  WellTyped (Var.Map.remove x Γ) (Var.Map.add x τ1 Δ) Θ e τ2 ->
  WellTyped Γ Δ Θ (Lambda x τ1 e) (Lolli τ1 τ2)

| WTFix : forall Γ Δ Θ f x e τ1 τ2,

  WellTyped (Var.Map.add f (Lolli (BANG τ1) τ2) (Var.Map.add x τ1 Γ)) Δ Θ e τ2 ->

  Var.Map.Empty Δ ->
  Var.Map.Empty Θ  ->
  f <> x ->

  WellTyped Γ Δ Θ (Fix f x τ1 τ2 e) (Lolli (BANG τ1) τ2)

| WTApp : forall Δ1 Δ2 Θ1 Θ2 τ Γ Δ Θ e1 e2 τ',
  WellTyped Γ Δ1 Θ1 e1 (Lolli τ τ') ->
  WellTyped Γ Δ2 Θ2 e2 τ ->

  Var.Map.Partition Δ Δ1 Δ2 ->
  Var.Map.Partition Θ Θ1 Θ2 ->

  WellTyped Γ Δ Θ (App e1 e2) τ'
.

Hint Constructors WellTyped : qoreo_db.


Definition WellTypedConfig (refs : Var.Map.t nat) e tau : Prop :=
  WellTyped (Var.Map.empty _) (Var.Map.empty _) refs e tau.



(** ** Type safety *)

Inductive multi_step : t -> Var.Map.t nat -> Config.t -> t -> Var.Map.t nat -> Config.t -> Prop :=
| Step0 : forall e Θ cfg, multi_step e Θ cfg e Θ cfg
| Step1 : forall e1 e2 e3 Θ1 Θ2 Θ3 cfg1 cfg2 cfg3,
  step e1 Θ1 cfg1 e2 Θ2 cfg2 ->
  multi_step e2 Θ2 cfg2 e3 Θ3 cfg3 ->
  multi_step e1 Θ1 cfg1 e3 Θ3 cfg3.

Definition can_step e Θ cfg :=
  exists e' Θ' cfg', step e Θ cfg e' Θ' cfg'.
