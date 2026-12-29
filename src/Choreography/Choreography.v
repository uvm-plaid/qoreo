(** 
Definition of choreographic language

Data structures:

  - `Insn.t`, `Expr.t` - Choreographic instructions and choreographies, respectively
  - `step` - small-step operational semantics
  - `WellTyped` - typing relation

Theorems:
  - `wt_subst_lin`, `wt_subst_bang`: substitution lemmas for linear and non-linear variables respectively
  - `WellTyped_preservation`: preservation of the typing relation with respect to the step relation
  - `WellScoped_preservation`: preservation of the configuration well-scopedness relation with respect to the step relation
  - `preservation`: conjunction of the previous two lemmas
  - 'progress': well-typed choreographies are either values or can take a step
  - `safety`: top-level type safety theorem


*)

From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.


From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms (* for Proper *).


Module Label.
    Inductive t :=
    | Send : Actor.t -> Expr.t -> Actor.t -> t
    | EPR  : Actor.t -> Actor.t -> t
    | Loc  : Actor.t -> t
    (*| Subst : Actor.FSet.t -> t (* possibly multiple local actions happening at once *) *)
    | Epsilon (* don't count these *) : t
    | If   : Actor.t -> bool -> Actor.FSet.t -> t
    .

    Inductive WellFormed : Label.t -> Prop :=
    | WFLSend : forall A v B, A <> B -> WellFormed (Send A v B)
    | WFLEPR : forall A B, A <> B -> WellFormed (EPR A B)
    | WFLLoc : forall A, WellFormed (Loc A)
    | WFLIf  : forall A v Bs, ~ Actor.FSet.In A Bs ->
               WellFormed (If A v Bs)
    .

    Definition actors (l : t) : Actor.FSet.t :=
        match l with
        | Send A _ B | EPR A B => Actor.FSet.add A (Actor.FSet.singleton B)
        | Loc A    => Actor.FSet.singleton A
        (*| Subst As => As*)
        | Epsilon => Actor.FSet.empty
        | If A _ Bs => Actor.FSet.add A Bs
        end.
End Label.

Module Typ.
  Inductive t :=
  | Local : Actor.t -> Expr.Typ.t -> t
  | Unit : t
  | Tensor : t -> t -> t
  .

  Fixpoint eqb (tp1 tp2 : t) : bool :=
    match tp1, tp2 with
    | Local A1 tp1', Local A2 tp2' =>
      if Actor.eq_dec A1 A2
      then Expr.Typ.eqb tp1' tp2'
      else false
    | Unit, Unit => true
    | Tensor tp11 tp12, Tensor tp21 tp22 =>
      eqb tp11 tp21 && eqb tp12 tp22
    | _, _ => false
    end.

  Fixpoint actors (typ : t) : Actor.FSet.t :=
    match typ with
    | Local A _ => Actor.FSet.singleton A
    | Unit => Actor.FSet.empty
    | Tensor typ1 typ2 => Actor.FSet.union (actors typ1) (actors typ2)
    end.
End Typ.

Open Scope qoreo_scope.
Import List.ListNotations.

Module Pattern.
  Inductive t :=
  | Loc : Actor.t -> Expr.Pattern.t -> t
  | Unit : t
  | Pair : t -> t -> t
  .

  Fixpoint actors (p : t) : Actor.FSet.t :=
    match p with
    | Loc A _ => Actor.FSet.singleton A
    | Unit => Actor.FSet.empty
    | Pair p1 p2 => Actor.FSet.union (actors p1) (actors p2)
    end.

    Fixpoint in_pat A (x : Var.t) (p : Pattern.t) : bool :=
      match p with
      | Loc B p' =>
        if Actor.eq_dec A B
        then if Var.Map.FSetProofs.in_dec x (Expr.Pattern.vars p')
        then true
        else false
        else false
      | Pattern.Unit => false
      | Pattern.Pair p1 p2 => in_pat A x p1 || in_pat A x p2
      end.
    
    (* Assume v is a value of the same type as p *)
  Import ChorEnv.Notation.

  Inductive WellTyped : ChorEnv.t Expr.Typ.t -> ChorEnv.t Expr.Typ.t -> t -> Typ.t -> Prop :=

  | WTLoc : forall G D A p tau,

    ChorEnv.EmptyExcept (Actor.FSet.singleton A) G ->
    ChorEnv.EmptyExcept (Actor.FSet.singleton A) D ->
    Expr.Pattern.WellTyped (G!!A) (D!!A) p tau ->

    WellTyped G D (Loc A p) (Typ.Local A tau)

  | WTUnit : forall G D,
    ChorEnv.Empty G ->
    ChorEnv.Empty D ->
    WellTyped G D Unit Typ.Unit

  | WTPair : forall G1 G2 D1 D2 G D p1 p2 tau1 tau2,
    
    WellTyped G1 D1 p1 tau1 ->
    WellTyped G2 D2 p2 tau2 ->

    ChorEnv.Partition D D1 D2 ->
    ChorEnv.Partition G G1 G2 ->

    WellTyped G D (Pair p1 p2) (Typ.Tensor tau1 tau2)

  .


  Lemma WellTypedProper' : forall G D p tau,
    WellTyped G D p tau ->
    forall G' D',
    ChorEnv.Equal G G' ->
    ChorEnv.Equal D D' -> 
    WellTyped G' D' p tau.
  Proof.
    intros G D p tau H.
    induction H; intros G' D' HG HD.
    - econstructor.
      + unfold ChorEnv.EmptyExcept in *.
        intros B HB.
        unfold Var.Map.Empty, Var.Map.Raw.Empty in *.
        intros x e Hmap.
        apply (H B HB x e).
        apply (proj2
          (Var.Map.Properties.F.find_mapsto_iff (G !! B) x e)).
        rewrite (HG B x).
        apply (proj1
          (Var.Map.Properties.F.find_mapsto_iff (G' !! B) x e)).
        exact Hmap.
      + unfold ChorEnv.EmptyExcept in *.
        intros B HB.
        unfold Var.Map.Empty, Var.Map.Raw.Empty in *.
        intros x e Hmap.
        apply (H0 B HB x e).
        apply (proj2
          (Var.Map.Properties.F.find_mapsto_iff (D !! B) x e)).
        rewrite (HD B x).
        apply (proj1
          (Var.Map.Properties.F.find_mapsto_iff (D' !! B) x e)).
        exact Hmap.
      + eapply BaseProofs.Pattern_WellTyped_context_equal;
          [exact H1 | apply HG | apply HD].
    - econstructor.
      + unfold ChorEnv.Empty, ChorEnv.Equal, Var.Map.Equal in *.
        intros A x.
        rewrite <- (HG A x).
        exact (H A x).
      + unfold ChorEnv.Empty, ChorEnv.Equal, Var.Map.Equal in *.
        intros A x.
        rewrite <- (HD A x).
        exact (H0 A x).
    - econstructor.
      + eapply IHWellTyped1; reflexivity.
      + eapply IHWellTyped2; reflexivity.
      + unfold ChorEnv.Partition, Var.Map.Partition,
          Var.Map.Properties.Partition in *.
        intros A.
        specialize (H1 A).
        destruct H1 as [Hdisj Hmaps].
        split; [exact Hdisj |].
        intros x e.
        split; intro Hmap.
        * apply (proj1 (Hmaps x e)).
          apply (proj2
            (Var.Map.Properties.F.find_mapsto_iff (D !! A) x e)).
          rewrite (HD A x).
          apply (proj1
            (Var.Map.Properties.F.find_mapsto_iff (D' !! A) x e)).
          exact Hmap.
        * apply (proj2
            (Var.Map.Properties.F.find_mapsto_iff (D' !! A) x e)).
          rewrite <- (HD A x).
          apply (proj1
            (Var.Map.Properties.F.find_mapsto_iff (D !! A) x e)).
          apply (proj2 (Hmaps x e)).
          exact Hmap.
      + unfold ChorEnv.Partition, Var.Map.Partition,
          Var.Map.Properties.Partition in *.
        intros A.
        specialize (H2 A).
        destruct H2 as [Hdisj Hmaps].
        split; [exact Hdisj |].
        intros x e.
        split; intro Hmap.
        * apply (proj1 (Hmaps x e)).
          apply (proj2
            (Var.Map.Properties.F.find_mapsto_iff (G !! A) x e)).
          rewrite (HG A x).
          apply (proj1
            (Var.Map.Properties.F.find_mapsto_iff (G' !! A) x e)).
          exact Hmap.
        * apply (proj2
            (Var.Map.Properties.F.find_mapsto_iff (G' !! A) x e)).
          rewrite <- (HG A x).
          apply (proj1
            (Var.Map.Properties.F.find_mapsto_iff (G !! A) x e)).
          apply (proj2 (Hmaps x e)).
          exact Hmap.
  Qed.

  
  #[global] Instance WellTypedProper : Proper (ChorEnv.Equal ==> ChorEnv.Equal ==> eq ==> eq ==> iff) WellTyped.
  Proof.
    intros ? ? HG ? ? HD ? p ? ? tau ?; subst.
    split; intros; eapply WellTypedProper'; eauto;
      symmetry; auto.
  Qed.

  Fixpoint remove_domain {X} (p : t) (σ : ChorEnv.t X) : ChorEnv.t X :=
    match p with
    | Loc A p0 => Actor.Map.add A (Var.Map.setminus (Expr.Pattern.vars p0) (ChorEnv.find A σ)) σ
    | Unit => σ
    | Pair p1 p2 => remove_domain p1 (remove_domain p2 σ)
    end.


  #[global] Instance remove_domain_Proper : forall X, Proper (eq ==> ChorEnv.Equal ==> ChorEnv.Equal) (@remove_domain X).
  Proof.
    intros X ? p ?; subst.
    induction p as [A p0 | | p1 ? p2];
      intros σ1 σ2 Hσ;
      simpl.
    * rewrite Hσ. reflexivity.
    * auto.
    * specialize (IHp1 (remove_domain p2 σ1) (remove_domain p2 σ2)).
      apply IHp1.
      apply IHp2; auto.
  Qed.

  Lemma find_remove_domain : forall p X G0 D0 τ A (G : ChorEnv.t X),
    Choreography.Pattern.WellTyped G0 D0 p τ ->
    Var.Map.Equal
        (ChorEnv.find A (Choreography.Pattern.remove_domain p G))
        (Var.Map.setminus (Var.FSet.union (Var.Map.domain (ChorEnv.find A G0)) (Var.Map.domain (ChorEnv.find A D0))) (ChorEnv.find A G)).
  Proof.
    induction p as [A0 p0 | | p1 p2];
        intros ? ? ? ? ? ? HWT;
        inversion HWT; subst; clear HWT.
    * simpl.
        autorewrite with var_db.
        Actor.Map.Tactics.compare A A0.
        2:{
        ChorEnv.specialize_with A.
        Actor.simplify.
        assert (Heq' : A0 <> A) by auto.
        specialize (H1 Heq').
        specialize (H4 Heq').
        Var.simplify.
        rewrite H1. rewrite H4.
        Var.simplify.
        }
        { erewrite Expr.Pattern.WT_pattern_vars; eauto.
        intros z. Var.simplify.
        }

    * simpl. ChorEnv.specialize_with A.
        rewrite H, H0.
        Var.simplify.
        
    * simpl.
        rename IHp1 into IHp2, p2 into IHp1, p3 into p2.
        erewrite IHp1; eauto.
        erewrite IHp2; eauto.
        ChorEnv.specialize_with A.
        Var.Map.Tactics.reflect_partition.
        rewrite Heq, Heq0.
        Var.simplify.
        intros z.
        Var.simplify.
        repeat match goal with
        | [ |- context[Var.Map.FSetProofs.in_dec ?x ?X ]] =>
        destruct (Var.Map.FSetProofs.in_dec x X); auto
        end;
        Var.simplify.
  Qed.

  (* The following judgment, Adds Γ Δ p τ Γ' Δ',
    adds the variables in p of type τ to Γ;Δ will result in Γ';Δ'
  *)
  Inductive Extends Γ Δ p τ Γ' Δ' : Prop :=
  | Extend :  forall Γ0 Δ0,
    WellTyped Γ0 Δ0 p τ ->
    (* It's okay for the variables in Γ0 or Δ0 to occur in Γ; they will just be shadowed. It's not okay for any of the variables to occur in Δ. *)
    (* Add Δ0 to Δ *)
    ChorEnv.Partition Δ' Δ Δ0 ->
    (* Add Γ0 to Γ⧵Δ0 *)
    ChorEnv.Equal Γ'
      (ChorEnv.concat Γ0 (remove_domain p Γ)) ->

    Extends Γ Δ p τ Γ' Δ'.

  Lemma Extends_proper : forall G1 G2 D1 D2 G1' G2' D1' D2' p T,
    ChorEnv.Equal G1 G2 ->
    ChorEnv.Equal D1 D2 ->
    ChorEnv.Equal G1' G2' ->
    ChorEnv.Equal D1' D2' ->
    Extends G1 D1 p T G1' D1' ->
    Extends G2 D2 p T G2' D2'.
  Proof.
    intros.
    inversion H3; subst; clear H3.
    econstructor; eauto.
    rewrite <- H0, <- H2; auto.
    rewrite <- H1, <- H; auto.
  Qed.

  #[global] Instance ExtendsProper : Proper (ChorEnv.Equal ==> ChorEnv.Equal ==> eq ==> eq ==> ChorEnv.Equal ==> ChorEnv.Equal ==> iff) Extends.
  Proof.
    intros ? ? HG ? ? HD ? p ? ? T ? ? ? HG' ? ? HD'; subst.
    split; eapply Extends_proper; eauto;
      symmetry; auto.
  Qed.

End Pattern.


Module Choreography.
    Inductive t : Type :=

    | LetIn : Pattern.t -> t -> t -> t

    | Loc : Actor.t -> Expr.t -> t

    | Unit   : t
    | Pair    : t -> t -> t
    | Send : Actor.t -> Expr.t -> Actor.t -> t
    | EPR : Actor.t -> Actor.t -> t
    | If  : Actor.t -> Expr.t -> t -> t -> t
    .

    Fixpoint actors (C : t) : Actor.FSet.t :=
      match C with
      | Loc A _ (*| Var A _*) => Actor.FSet.singleton A
      | LetIn p C1 C2 =>
        Actor.FSet.union (Pattern.actors p) (Actor.FSet.union (actors C1) (actors C2))
      
      | Unit => Actor.FSet.empty
      | Pair C1 C2 =>
          Actor.FSet.union (actors C1) (actors C2)
      | Send A _ B | EPR A B =>
          Actor.FSet.add A (Actor.FSet.singleton B)
      | If A _ C1 C2 =>
        Actor.FSet.add A (Actor.FSet.union (actors C1) (actors C2))
      end.


    Fixpoint subst (σ : ChorEnv.t Expr.t) (C : t) : t :=
      match C with
      | Loc B e => Loc B (Expr.Substitution.subst (ChorEnv.find B σ) e) 

      | LetIn p C1 C2 =>
          LetIn p (subst σ C1) 
            (subst (Pattern.remove_domain p σ) C2)

      | Unit => Unit
      | Pair C1 C2 => Pair (subst σ C1) (subst σ C2)
      | Send B1 e B2 => Send B1 (Expr.Substitution.subst (ChorEnv.find B1 σ) e) B2
      | EPR B1 B2 => EPR B1 B2
      | If B e C1 C2 =>
        If B (Expr.Substitution.subst (ChorEnv.find B σ) e)
           (subst σ C1)
           (subst σ C2)
      end.


    #[global] Instance substProper :
      Proper (ChorEnv.Equal ==> eq ==> eq) Choreography.Choreography.subst.
    Proof.
      intros s1 s2 Hs ? C ?; subst.
      revert s1 s2 Hs.
      induction C; intros ? ? Hs; simpl; auto.
      * erewrite IHC1; eauto.
        erewrite IHC2; eauto.
        rewrite Hs. reflexivity.
      * rewrite Hs. reflexivity.
      * erewrite IHC1; eauto.
        erewrite IHC2; eauto.
      * rewrite Hs. reflexivity.
      * erewrite IHC1; eauto.
        erewrite IHC2; eauto.
        rewrite Hs. reflexivity.
    Qed.


    Fixpoint substitution_of_pattern (p : Pattern.t) (V : t) : ChorEnv.t Expr.t :=
      match p, V with
      | Pattern.Loc A p', Loc A' v =>
        if Actor.eq_dec A A'
        then Actor.Map.singleton A (Expr.Substitution.of_pattern p' v)
        else ChorEnv.empty

      | Pattern.Unit, _ => ChorEnv.empty
      | Pattern.Pair p1 p2, Pair V1 V2 =>
        ChorEnv.concat (substitution_of_pattern p1 V1) (substitution_of_pattern p2 V2)
      | _, _ => ChorEnv.empty
      end.


    Definition subst_pat (p : Pattern.t) (v : t) (C : t) : t :=
      subst (substitution_of_pattern p v) C.

    
    Inductive Val : t -> Prop :=
    | VLoc : forall A v, Expr.Val v -> Val (Loc A v)
    | VUnit : Val Unit
    | VPair : forall v1 v2, Val v1 -> Val v2 -> Val (Pair v1 v2)
    .


  (* TODO: lemmas about the actors that occur in (subst ...) and (subst ...) *)


    Definition rebound_in A (x : Var.t) (C : t) : bool :=
      match C with
      | LetIn p _ _ => Pattern.in_pat A x p
      | _ => false
      end.

End Choreography.
Import Choreography.

    Inductive step :
              Choreography.t -> ChorEnv.t nat -> Config.t ->
              Label.t ->
              Choreography.t -> ChorEnv.t nat -> Config.t ->
              Prop :=

    | LetInC : forall (p : Pattern.t) C1 C2 T cfg l C1' T' cfg',
      step C1 T cfg l C1' T' cfg' ->

      step (LetIn p C1 C2) T cfg l (LetIn p C1' C2) T' cfg'

    | LetInLocalB : forall A p v C T cfg C' T' cfg',

      Expr.Val v ->
      C' = subst (Actor.Map.singleton A (Expr.Substitution.of_pattern p v)) C ->
      ChorEnv.Equal T' T ->
      cfg' = cfg ->

      step (LetIn (Pattern.Loc A p) (Loc A v) C) T cfg
           (Label.Loc A)
           C' T' cfg'

    | LetInPairB : forall p1 p2 v1 v2 C T cfg T' cfg',

      Val v1 -> Val v2 ->
      ChorEnv.Equal T' T ->
      cfg' = cfg ->

      step (LetIn (Pattern.Pair p1 p2) (Pair v1 v2) C) T cfg
           Label.Epsilon
           (LetIn p1 v1 (LetIn p2 v2 C)) T' cfg'

    | LetInUnitB : forall C T cfg T' cfg',

      ChorEnv.Equal T' T ->
      cfg' = cfg ->

      step (LetIn Pattern.Unit Unit C) T cfg
           Label.Epsilon
           C T' cfg'

    | LetInDelay : forall (p : Pattern.t) C1 C2 T cfg l C2' T' cfg',

      step C2 T cfg l C2' T' cfg' ->
      Actor.FSet.Empty (Actor.FSet.inter (Label.actors l) (actors C1)) ->

      step (LetIn p C1 C2) T cfg
           l
           (LetIn p C1 C2') T' cfg'

  
    | LocC : forall ThetaA' e A T cfg e' T' cfg',
      Expr.step e (ChorEnv.find A T) cfg e' ThetaA' cfg' ->
      ChorEnv.Equal T' (Actor.Map.add A ThetaA' T) ->

      step (Loc A e) T cfg
           (Label.Loc A)
           (Loc A e') T' cfg'
    
    | PairC1 : forall (C1 C2 : t) T cfg l C1' T' cfg',
      step C1 T cfg l C1' T' cfg' ->
      step (Pair C1 C2) T cfg l (Pair C1' C2) T' cfg'
    
    | PairC2 : forall (C1 C2 : t) T cfg l C2' T' cfg',
      Choreography.Val C1 ->
      step C2 T cfg l C2' T' cfg' ->
      step (Pair C1 C2) T cfg l (Pair C1 C2') T' cfg'

    | SendC : forall ThetaA' A e e' B T cfg T' cfg',
      Expr.step e (ChorEnv.find A T) cfg e' ThetaA' cfg' ->

      ChorEnv.Equal T' (Actor.Map.add A ThetaA' T) ->
      
      step (Send A e B) T cfg
           (Label.Loc A)
           (Send A e' B) T' cfg'

    | SendB : forall A v B T cfg T' cfg',

      Expr.Val v ->
      ChorEnv.Equal T' T ->
      cfg' = cfg ->
      A <> B ->

      step (Send A v B) T cfg
           (Label.Send A v B)
           (Loc B v) T' cfg'


  | EPRB : forall q1 q2 T0 A B T cfg C' T' cfg',

      C' = (Pair (Loc A (Expr.QRef q1)) (Loc B (Expr.QRef q2))) ->
      ChorEnv.epr A B T cfg = (q1, q2, T0, cfg') ->
      ChorEnv.Equal T' T0 ->
      A <> B ->

      step (EPR A B) T cfg
           (Label.EPR A B) 
           C' T' cfg'
  (* Do we also need EPRB'? *)

  | IfC : forall ThetaA' A e e' C1 C2 T cfg T' cfg',
      Expr.step e (ChorEnv.find A T) cfg e' ThetaA' cfg' ->

      ChorEnv.Equal T' (Actor.Map.add A ThetaA' T) ->
      
      step (If A e C1 C2) T cfg
           (Label.Loc A)
           (If A e' C1 C2) T' cfg'

  | IfB : forall A (C1 C2 : t) T cfg (b : bool) X C' T' cfg',

      (C' = if b then C1 else C2) ->
      Actor.FSet.Equal X (Actor.FSet.remove A (Actor.FSet.union (actors C1) (actors C2))) ->

      ChorEnv.Equal T' T ->
      cfg' = cfg ->

      step (If A (Expr.Bit b) C1 C2) T cfg
           (Label.If A b X)
           C' T' cfg'
  .


Lemma stepProper' : forall C Theta1 cfg l C' Theta1' cfg',
  Choreography.step C Theta1 cfg l C' Theta1' cfg' ->
  forall Theta2 Theta2',
    ChorEnv.Equal Theta1 Theta2 ->
    ChorEnv.Equal Theta1' Theta2' ->
    Choreography.step C Theta2 cfg l C' Theta2' cfg'.
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  induction Hstep; intros Theta2 Theta2' Heq Heq';
    try rewrite Heq in *;
    try rewrite Heq' in *;
    try (econstructor; eauto; fail).
  * (* EPR case *)
    unfold ChorEnv.epr in *.
    destruct (Config.epr_cfg cfg) as [[q1' q2'] cfg0]
      eqn:Hcfg.
    inversion H0; subst; clear H0.
    eapply EPRB. eauto.
    {
      unfold ChorEnv.epr.
      rewrite Hcfg.
      reflexivity.
    }
    { rewrite <- Heq.
      auto.
    }
    { auto. }
Qed.


Global Instance stepProper : Proper (eq ==> ChorEnv.Equal ==> eq ==> eq ==> eq ==> ChorEnv.Equal ==> eq ==> iff) (Choreography.step).
Proof.
  intros ? C ? Theta1 Theta2 HTheta ? cfg ? ? l ? ? C' ? Theta1' Theta2' HTheta' ? cfg' ?; subst.
  split; intros Hstep; eapply stepProper'; eauto.
  all: (symmetry; auto).
Qed.


Inductive multi_step : Choreography.t -> ChorEnv.t nat -> Config.t -> Choreography.t -> ChorEnv.t nat -> Config.t -> Prop :=
| Step0 : forall e Theta cfg, multi_step e Theta cfg e Theta cfg
| Step1 : forall e1 e2 e3 Theta1 Theta2 Theta3 cfg1 cfg2 cfg3 l,
  step e1 Theta1 cfg1 l e2 Theta2 cfg2 ->
  multi_step e2 Theta2 cfg2 e3 Theta3 cfg3 ->
  multi_step e1 Theta1 cfg1 e3 Theta3 cfg3.

Import ChorEnv.Notation.
(** Typing Relation *)
Inductive WellTyped :
  ChorEnv.t Expr.Typ.t -> ChorEnv.t Expr.Typ.t -> ChorEnv.t nat -> Choreography.t -> Typ.t -> Prop :=

| WTLetIn : forall D1 D2 T1 T2 G' D2' tau G D T p C1 C2 tau',
  WellTyped G D1 T1 C1 tau ->

  Pattern.Extends G D2 p tau G' D2' ->
  WellTyped G' D2' T2 C2 tau' ->

  ChorEnv.Partition D D1 D2 ->
  ChorEnv.Partition T T1 T2 ->
  
  WellTyped G D T (LetIn p C1 C2) tau'

| WTLoc : forall G D T A e tau,

  Expr.WellTyped (G!!A) (D!!A) (T!!A) e tau ->

  ChorEnv.EmptyExcept (Actor.FSet.singleton A) D ->
  ChorEnv.EmptyExcept (Actor.FSet.singleton A) T ->

  WellTyped G D T (Loc A e) (Typ.Local A tau)

| WTUnit : forall G D T,
  ChorEnv.Empty D ->
  ChorEnv.Empty T ->
  WellTyped G D T Unit Typ.Unit

| WTPair : forall D1 D2 T1 T2 G D T C1 C2 tau1 tau2,

  WellTyped G D1 T1 C1 tau1 ->
  WellTyped G D2 T2 C2 tau2 ->

  ChorEnv.Partition D D1 D2 ->
  ChorEnv.Partition T T1 T2 ->

  WellTyped G D T (Pair C1 C2) (Typ.Tensor tau1 tau2)

| WTSend : forall G D T A e B tau,

    Expr.WellTyped (G!!A) (D!!A) (T!!A) e (Expr.Typ.BANG tau) ->

    ChorEnv.EmptyExcept (Actor.FSet.singleton A) D ->
    ChorEnv.EmptyExcept (Actor.FSet.singleton A) T ->
    A <> B ->

    WellTyped G D T (Choreography.Send A e B) (Typ.Local B (Expr.Typ.BANG tau))

| WTEPR : forall G D T A B,

    ChorEnv.Empty D ->
    ChorEnv.Empty T ->
    A <> B ->

    WellTyped G D T (Choreography.EPR A B) (Typ.Tensor (Typ.Local A Expr.Typ.QUBIT) (Typ.Local B Expr.Typ.QUBIT))

| WTIf : forall D' T' DeltaA ThetaA G D T A e C1 C2 tau,

    Expr.WellTyped (G!!A) DeltaA ThetaA e Expr.Typ.BIT ->
    WellTyped G D' T' C1 tau ->
    WellTyped G D' T' C2 tau ->

    ChorEnv.Partition D (Actor.Map.singleton A DeltaA) D' ->
    ChorEnv.Partition T (Actor.Map.singleton A ThetaA) T' ->

    WellTyped G D T (Choreography.If A e C1 C2) tau
.


Lemma WellTypedProper' : forall G D T C tau,
  WellTyped G D T C tau ->
  forall G' D' T',
  ChorEnv.Equal G G' ->
  ChorEnv.Equal D D' -> 
  ChorEnv.Equal T T' ->
  WellTyped G' D' T' C tau.
Proof.
  intros G D T C tau HWT.
  induction HWT; intros G0' D0' T0' HG HD HT;
    try (constructor;
      try rewrite <- HG;
      try rewrite <- HD;
      try rewrite <- HT;
      auto).
  * econstructor.
    { eapply IHHWT1; eauto; reflexivity. }
    { rewrite <- HG. eauto. }
    { eapply IHHWT2; eauto; reflexivity. }
    { rewrite <- HD. eauto. }
    { rewrite <- HT; auto. }

  * econstructor;
      try rewrite <- HD;
      try rewrite <- HT;
      eauto.
    { eapply IHHWT1; eauto; reflexivity. }
    { eapply IHHWT2; eauto; reflexivity. }

  * econstructor;
      try rewrite <- HG;
      try rewrite <- HD;
      try rewrite <- HT;
      eauto.
    { eapply IHHWT1; eauto; reflexivity. }
    { eapply IHHWT2; eauto; reflexivity. }
Qed.
    
Global Instance WellTypedProper :
  Proper (ChorEnv.Equal ==> ChorEnv.Equal ==> ChorEnv.Equal ==> eq ==> eq ==> iff) WellTyped.
Proof.
  intros G1 G2 HG D1 D2 HD T1 T2 HT ? e ? ? tau ?; subst.
  split; intros; eapply WellTypedProper'; eauto;
    symmetry; auto.
Qed.

