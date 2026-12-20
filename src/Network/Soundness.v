From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Network EPP Proofs.

From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms (* for Proper *).
Require Import Stdlib.Program.Equality.

Module Label := Choreography.Label.
Module Choreography := Choreography.Choreography.

From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Require Import Stdlib.Structures.Equalities.
Import Actor.Map.Tactics.

Import ChorEnv.Notation.
Open Scope qoreo_scope.


Lemma actors_subst_eq : forall C σ,
  Actor.FSet.Equal
    (EPP.Choreography.actors (Choreography.subst σ C))
    (EPP.Choreography.actors C).
Admitted.


Lemma remove_domain_eq : forall p X (σ : ChorEnv.t X) A,
  Var.Map.Equal
    (Choreography.Pattern.remove_domain p σ !! A)
    (Var.Map.setminus (Expr.Pattern.vars (EPP.Pattern.epp A p)) (σ !! A)).
  intros p.
  induction p as [B p | | p1 IH1 p2 IH2]; intros ? ? ?.
    + simpl. autorewrite with var_db.
      Actor.Map.Proofs.compare A B.
      { reflexivity. }
      { simpl. rewrite Var.Map.FSetProofs.setminus_empty. reflexivity. }
    + simpl. rewrite Var.Map.FSetProofs.setminus_empty. reflexivity.
    + simpl. rewrite IH1. rewrite IH2.
      Var.simplify.
Qed.

Lemma subst_unit : forall s σ,
  Network.Process.Equal (Network.Process.subst σ (EPP.Shape.unit s)) (EPP.Shape.unit s).
Proof.
  induction s; intros; simpl; try reflexivity.
  rewrite IHs1, IHs2. reflexivity.
Qed.

Ltac compare_in_next :=
  match goal with
  | [ |- context[Actor.Map.FSetProofs.in_dec ?A ?X]] =>
    let Hin := fresh "Hin" in
    destruct (Actor.Map.FSetProofs.in_dec A X)
      as [Hin | Hin]
  end.


Lemma epp_unit_pattern : forall p s A,
  EPP.Shape.WellFormedPattern p s ->
  ~ Actor.FSet.In A (Choreography.Pattern.actors p) ->
  EPP.Pattern.epp A p = EPP.Shape.unit_pat s.
Proof.
  intros ? ? ? HWF.
  induction HWF; intros Hin; simpl in *; auto.
  * Actor.simplify.
  * Actor.simplify.
    rewrite IHHWF1, IHHWF2; auto.
Qed.


Lemma vars_unit_pat : forall s,
  Var.FSet.Equal (Expr.Pattern.vars (EPP.Shape.unit_pat s)) Var.FSet.empty.
Proof.
  induction s; simpl; Var.simplify.
  rewrite IHs1, IHs2. intros z. Var.solve.
Qed.


Lemma subst_local : forall C s A σ,
  EPP.Shape.WellFormedChoreography C s ->
  Network.Process.Equal
    (EPP.Process.epp A (Choreography.subst σ C) s)
  (* Note, since SendIf has an FSet of actors in it, equality must be replaced by something that respects equivalence of actor sets *)
    (Network.Process.subst (σ!!A) (EPP.Process.epp A C s)).
Proof.
  induction C; intros; simpl; auto.
  * inversion H; subst; clear H.
    compare_in_next;
      rewrite actors_subst_eq in *;
      compare_in_next; try contradiction;
      simpl.
    + 
      erewrite EPP.Shape.of_typ_pat; eauto.
      rewrite IHC1, IHC2; auto.
      apply Network.Process.CLetIn; try reflexivity.
      f_equiv.
      rewrite remove_domain_eq.
      reflexivity.
    + rewrite IHC2; auto.
      rename t into p.
      f_equiv; auto.

      rewrite remove_domain_eq.
      
      assert (~ Actor.FSet.In A (Choreography.Pattern.actors p)).
      {
        erewrite EPP.Shape.in_pat_in_shape_iff; eauto.
        intros Hin'.
        eapply EPP.Shape.in_choreography_in_shape in Hin';
          eauto.
      }

      assert (Hp : EPP.Pattern.epp A p = EPP.Shape.unit_pat s1).
      {
        apply epp_unit_pattern; auto.
      }
      rewrite Hp.
      assert (Hvars : Var.FSet.Equal (Expr.Pattern.vars (EPP.Shape.unit_pat s1)) Var.FSet.empty).
      { apply vars_unit_pat. }

      rewrite Hvars.
      rewrite Var.Map.FSetProofs.setminus_empty.
      reflexivity.
      
  * Actor.simplify.
  * reflexivity.
  * inversion H; subst; clear H.
    rewrite IHC1, IHC2; auto; try reflexivity.
  * Actor.simplify.
  * Actor.simplify.
  * 
    rename t into B.
    inversion H; subst; clear H.
    simpl.
    Actor.simplify.
    { (* A = B *)
      rewrite IHC1, IHC2; auto.
      simpl.
      repeat rewrite actors_subst_eq.
      reflexivity.
    }
    compare_in_next; Actor.simplify.
    {
      rewrite IHC1, IHC2; auto.
      compare_in_next. 
      2:{ Actor.simplify. exfalso.
        repeat rewrite actors_subst_eq in *.
        apply Hin. split; auto.
      }
      Actor.simplify.
    }
    {
      repeat rewrite actors_subst_eq in *.
      compare_in_next. 
      { Actor.simplify. }
      Actor.simplify.
      Search Network.Process.subst EPP.Shape.unit.
      rewrite subst_unit.
      reflexivity.
    }
Qed.



(*
Fixpoint unit_process (T : Choreography.Typ.t) : Network.Process.t :=
  match T with
  | Choreography.Typ.Local _ _ | Choreography.Typ.Unit => 
    Network.Process.Ret Expr.Unit
  | Choreography.Typ.Tensor T1 T2 =>
    Network.Process.Pair (unit_process T1) (unit_process T2)
  end.
  *)


Lemma EquivStep : forall P1 P2,
  Network.Process.EquivR P1 P2 ->
  Network.Process.Equiv P1 P2.
Proof.
  intros.
  eapply Network.Process.BaseCong; eauto.
  reflexivity.
  reflexivity.
Qed.

Lemma LetIn_unit_equiv : forall s P,
  Network.Process.Equiv
    (Network.Process.LetIn (EPP.Shape.unit_pat s) (EPP.Shape.unit s) P)
    P.
Proof.
  induction s; intros P; simpl.
  * apply EquivStep. constructor.
  * apply EquivStep. constructor.
  * rewrite <- (IHs1 P) at 2.
    rewrite <- (IHs2 P) at 2.
    apply EquivStep. constructor.
Qed.
Lemma LetIn_unit_equiv' : forall p P1 P2 s,
  p = EPP.Shape.unit_pat s ->
  Network.Process.Equiv P1 (EPP.Shape.unit s) ->
  Network.Process.Equiv
    (Network.Process.LetIn p P1 P2)
    P2.
Admitted.


Lemma epp_unit_process : forall C s A,
  EPP.Shape.WellFormedChoreography C s ->
  ~ Actor.FSet.In A (Choreography.actors C) ->
  Network.Process.Equal
    (EPP.Process.epp A C s)
    (EPP.Shape.unit s).
Proof.
  intros ? ? ? HWT.
  induction HWT; simpl; intros Hin; auto.
  * simpl in *. Actor.simplify.
    
    erewrite epp_unit_pattern; eauto.
    replace (EPP.Shape.of_pat p) with s1.
    2:{
      erewrite EPP.Shape.of_typ_pat; eauto.
    }
    compare_in_next; try contradiction.
    rewrite IHHWT2; auto.
    reflexivity.

  * Actor.simplify.
  * reflexivity.
  * Actor.simplify. 
    rewrite IHHWT1, IHHWT2; auto.
    reflexivity.
  * Actor.simplify.
  * Actor.simplify.
  * Actor.simplify.
    compare_in_next; Actor.simplify.
Qed.


Lemma WFP_of_pat : forall p,
    EPP.Shape.WellFormedPattern p (EPP.Shape.of_pat p).
Proof.
  induction p; simpl; constructor; auto.
Qed.



Lemma Equal_Equiv : forall P1 P2,
  Network.Process.Equal P1 P2 ->
  Network.Process.Equiv P1 P2.
Admitted.

Lemma step_actors_subset : forall C T ρ l C' T' ρ',
  Choreography.step C T ρ l C' T' ρ' ->
  Actor.FSet.Subset
      (Choreography.actors C')
      (Choreography.actors C).
Admitted.

Lemma in_shape_in_chor : forall C s,
  EPP.Shape.WellFormedChoreography C s ->
  Actor.FSet.Subset
    (EPP.Shape.actors s)
    (Choreography.actors C).
    
Admitted.

Lemma WF_preservation : forall C T cfg l C' T' cfg',
  Choreography.step C T cfg l C' T' cfg' ->
  forall s,
  EPP.Shape.WellFormedChoreography C s <->
  EPP.Shape.WellFormedChoreography C' s.
Admitted.

Lemma epsilon_step_sound : forall C T ρ C' T' ρ',
  Choreography.step C T ρ
    Choreography.Label.Epsilon
    C' T' ρ' ->
  forall A s,
  EPP.Shape.WellFormedChoreography C s ->
  Network.Process.Equiv
    (EPP.Process.epp A C s)
    (EPP.Process.epp A C' s).
Proof.
  intros ? ? ? ? ? ? Hstep.
  dependent induction Hstep;
    subst; simpl in *; intros ? ? HWF;
    inversion HWF; subst; clear HWF.
  * compare_in_next.
    + (* A ∈ C1 *)
      erewrite EPP.Shape.of_typ_pat; eauto.
      compare_in_next.
      { rewrite IHHstep; auto. reflexivity. }
      { (* A ∈ C1, A ∉ C1' *)
        (* then [C1]_A -eps-> () *)
        assert (HWF' : EPP.Shape.WellFormedChoreography C1' s1).
        { 
          erewrite <- WF_preservation; eauto.
        }
        eapply LetIn_unit_equiv'.
        { (* goal: [p]_A = unit *)
          eapply epp_unit_pattern; eauto.
          intros Hinp.
          eapply EPP.Shape.in_pat_in_shape_iff in Hinp; eauto.
          erewrite in_shape_in_chor in Hinp; eauto.
        }
        { (* goal: [C1]_A == unit *)
          erewrite IHHstep; eauto.
          apply Equal_Equiv.
          eapply epp_unit_process; eauto.
        }
      }
    + (* A ∉ C1 *)
      assert (~ Actor.FSet.In A (Choreography.actors C1')).
      {
        erewrite step_actors_subset; eauto.
      }
      compare_in_next; try contradiction.
      reflexivity.

  * inversion H5; subst; clear H5.
    inversion H7; subst; clear H7.
    repeat compare_in_next;
      Actor.simplify.
    + apply EquivStep. constructor.
    + 
      eapply Network.Process.CongTrans.
      { apply EquivStep. constructor. }
      f_equiv.
      (* goal: let [p2]_A = [v2]_A in [C]_A
            =eps=> [C]_A *)
      Search Network.Process.LetIn Network.Process.Equiv.

      admit (* we're getting there *).
    + admit (* similar to the previous case *).

  * compare_in_next.
    { exfalso.
      contradict Hin.
      rewrite Actor.Map.FSetProperties.empty_iff. auto.
    }
    reflexivity.
  * compare_in_next.
    2:{ eapply IHHstep; eauto. }
    erewrite IHHstep; eauto. reflexivity.
    (*rewrite IHstep; auto.
    reflexivity.*)
  * rewrite IHHstep; auto.
    reflexivity.

  * rewrite IHHstep; auto. reflexivity.
Admitted.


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


(*
    P1 -eps-> P1' -l-> P2' -eps-> P0
                                  ^
                                 eps
                                  |
                                  P2
*)
Definition equiv_step P1 l P2 : Prop :=
  exists P1' P2' P0,
    Network.Process.Equiv P1 P1' /\
    Network.Process.step P1' l P2' /\
    Network.Process.Equiv P2' P0 /\
    Network.Process.Equiv P2 P0.

Lemma step_equiv_step : forall P1 l P2,
  Network.Process.step P1 l P2 ->
  equiv_step P1 l P2.
Proof.
  intros. exists P1, P2, P2.
  repeat split; auto; reflexivity.
Qed.

Lemma equiv_step_Proper' : forall P1 P1' l1 P2 P2' l2,
  Network.Process.Equiv P1 P1' ->
  equiv_step P1' l1 P2' ->
  Network.Process.Equiv P2 P2' ->
  Network.Label.Equiv l1 l2 ->
  equiv_step P1 l2 P2.
Proof.
  intros ? ? ? ? ? ? H1 Hstep H2 Hl.
  destruct Hstep as [P1'' [P2'' [P0 [H1' [Hstep [H2'' H2']]]]]].
  exists P1'', P2'', P0.
  repeat split.
  * rewrite H1. auto.
  * rewrite <- Hl. auto.
  * rewrite H2''. reflexivity.
  * rewrite H2. auto. 
Qed.

(*
#[global] Instance equiv_step_Proper :
  Proper
  (Network.Process.Equiv ==> Network.Label.Equiv ==> Network.Process.Equiv ==> IFF)
  equiv_step.
Proof.
  intros ? ? H ? ? Hl ? ? H'; subst.
  split; intros [? [? [? [? ?]]]].
  * eexists. eexists. repeat split.
    { rewrite <- H. eauto. }
    { rewrite <- Hl. eauto. }
    { rewrite <- H'. eauto. }

  * eexists. eexists. repeat split.
    { rewrite H. eauto. }
    { rewrite Hl. eauto. }
    { rewrite H'. eauto. }
Qed.
*)


(* this is equiv not equal because of
  (Ret v1, Ret v2) -eps-> Ret (v1,v2) *)
Lemma value_ret_value : forall V,
  Choreography.Val V ->
  forall B s, EPP.Shape.WellFormedChoreography V s ->
  exists v, 
    Network.Process.Equiv
      (EPP.Process.epp B V s)
      (Network.Process.Ret v)
    /\ Expr.Val v.
Proof.
  intros V HV.
  induction HV; intros B s HWT; simpl.
  * Actor.simplify.
    { eexists; split; eauto. reflexivity. }
    { eexists; split. reflexivity. constructor. }
  * eexists; split. reflexivity. constructor.
  * inversion HWT; subst; clear HWT.
    ChorEnv.specialize_with B.

    Var.simplify.
    destruct (IHHV1 B s1) as [v1' [IHV1 ?]]; auto.
    destruct (IHHV2 B s2) as [v2' [IHV2 ?]]; auto.
    exists (Expr.Pair v1' v2').
    split.
    { rewrite IHV1, IHV2. apply EquivStep. constructor. }
    { constructor; auto. }
Qed.


Lemma equiv_step_LetInC1 : forall p P1 P2 l l' p' P1' P2',
    equiv_step P1 l P1' ->
    Network.Process.Equal P2 P2' ->
    Network.Label.Equiv l l' ->
    p = p' ->
    equiv_step (Network.Process.LetIn p P1 P2)
                l'
                (Network.Process.LetIn p' P1' P2').
Proof.
  intros p P1 P2 l l' p' P1' P2' Hstep HP2 Hl ?; subst.
  destruct Hstep as [P0 [P0' [P0'' [H0 [Hstep0 [H0' H1']]]]]].
  (* P1 ->eps P0 -l-> P0' ->eps P1' *)
  exists (Network.Process.LetIn p' P0 P2).
  exists (Network.Process.LetIn p' P0' P2).
  exists (Network.Process.LetIn p' P0'' P2).
  rewrite <- Hl; clear l' Hl.
  rewrite H0; clear P1 H0.

  repeat split.
  * reflexivity.
  * apply Network.Process.LetInC; auto.
    reflexivity.
  * symmetry in HP2.
    f_equiv; auto.
  * symmetry in HP2.
    apply Equal_Equiv in HP2.
    rewrite HP2.
    rewrite H1'.
    reflexivity.
Qed.

Lemma equiv_step_LetInC2 : forall p P1 P2 l P2' s,
    equiv_step P2 l P2' ->
    Network.Process.Equiv P1 (EPP.Shape.unit s) ->
    p = EPP.Shape.unit_pat s ->
    equiv_step (Network.Process.LetIn p P1 P2)
                l
                (Network.Process.LetIn p P1 P2').
Proof.
  intros p P1 P2 l P2' s Hstep H1 Hp; subst.
  destruct Hstep as [P0 [P0' [P0'' [H0 [Hstep0 [H0' H0'']]]]]].
  
  exists P0.
  exists P0'.
  exists P0''.

  repeat split; auto.
  * rewrite H1. rewrite LetIn_unit_equiv. auto.
  * rewrite H1. rewrite LetIn_unit_equiv. auto.
Qed.


Lemma equiv_step_PairC1 : forall P1 P2 l P1' P2',
    equiv_step P1 l P1' ->
    Network.Process.Equal P2 P2' ->
    equiv_step (Network.Process.Pair P1 P2)
                l
                (Network.Process.Pair P1' P2').
Proof.
  intros P1 P2 l P1' P2' Hstep HP2.
  destruct Hstep as [P0 [P0' [P0'' [H0 [Hstep0 [H0' H0'']]]]]].
  (* P1 ->eps P0 -l-> P0' ->eps P1' *)
  exists (Network.Process.Pair P0 P2).
  exists (Network.Process.Pair P0' P2).
  exists (Network.Process.Pair P0'' P2).
  rewrite H0; clear P1 H0.

  repeat split.
  * reflexivity.
  * apply Network.Process.PairC1; auto.
    reflexivity.
  * rewrite H0'. reflexivity.
  * rewrite H0''.
    symmetry in HP2. 
    apply Equal_Equiv in HP2.
    rewrite HP2.
    reflexivity.
Qed.


Lemma equiv_step_PairC2 : forall P1 P2 l P1' P2' v,
    equiv_step P2 l P2' ->
    Expr.Val v ->
    Network.Process.Equiv P1 (Network.Process.Ret v) ->
    Network.Process.Equiv P1' (Network.Process.Ret v) ->
    equiv_step (Network.Process.Pair P1 P2)
                l
                (Network.Process.Pair P1' P2').
Proof.
  intros P1 P2 l P1' P2' v Hstep Hv HP1 HP2.
  destruct Hstep as [P0 [P0' [P0'' [H0 [Hstep0 [H0' H0'']]]]]].
  
  exists (Network.Process.Pair (Network.Process.Ret v) P0).
  exists (Network.Process.Pair (Network.Process.Ret v) P0').
  exists (Network.Process.Pair (Network.Process.Ret v) P0'').
  
  repeat split.
  * rewrite HP1. rewrite H0. reflexivity.
  * apply Network.Process.PairC2; auto.
  * rewrite H0'. reflexivity. 
  * rewrite H0''.
    f_equiv.
    auto.
Qed.
 
Lemma local_step_sound_eq :forall C T ρ A C' T' ρ',
  Choreography.step C T ρ
    (Choreography.Label.Loc A)
    C' T' ρ' ->
  forall s, EPP.Shape.WellFormedChoreography C s ->
  equiv_step
    (EPP.Process.epp A C s)
    (Network.Label.Internal (T!!A) ρ (T'!!A) ρ')
    (EPP.Process.epp A C' s).
Proof.
  intros ? ? ? ? ? ? ? H.
  dependent induction H; intros ? HWT; simpl in *.

  * inversion HWT; subst; clear HWT.
    assert (IH : equiv_step (EPP.Process.epp A C1 s1)
                    (Network.Label.Internal (T!!A) cfg (T'!!A) cfg')
                    (EPP.Process.epp A C1' s1)).
    { eapply IHstep; eauto. }
    replace (EPP.Shape.of_pat p) with s1.
    2:{ erewrite EPP.Shape.of_typ_pat; eauto. }
    compare_in_next.
    + (* A ∈ C1 *)
      compare_in_next.
      ++ (* A ∈  C1' *)
        eapply equiv_step_LetInC1; eauto;
          try reflexivity.
      ++ (* A ∉ C1' *)
        
        (* let [p] = [C1] in [C2]
           -eps-> let [p] = P0 in [C2]
           -l-> let [p] = P0' in [C2]
          where
          [C1'] -eps-> P0'
        *)
        (*
          since A ∉ C1', we know
          [C1']_A = ()       <-- actually Equal here
          so P0' = () as well
        *)
        (* Thus
           let [p] = [C1] in [C2]
           -eps-> let [p] = P0 in [C2]
           -l-> let [p] = P0' in [C2]
              = let () = () in [C2]
           -eps-> [C2] BUT WE NEED THE OTHER WAY...
        *)
        destruct IH as [P0 [P0' [P0'' [HP0 [IH [HP0' HP0'']]]]]].
        exists (Network.Process.LetIn (EPP.Pattern.epp A p) P0 (EPP.Process.epp A C2 s)).
        exists (Network.Process.LetIn (EPP.Pattern.epp A p) P0' (EPP.Process.epp A C2 s)).
        exists (EPP.Process.epp A C2 s).
        repeat split.
        - f_equiv. auto.
        - constructor; auto. reflexivity.
        - rewrite HP0'. 
        
          eapply LetIn_unit_equiv'; eauto.
          {
            Search EPP.Shape.unit_pat.
            eapply epp_unit_pattern; eauto.
            Search Choreography.Pattern.actors.
            intros Hinp.
            erewrite EPP.Shape.in_pat_in_shape_iff in Hinp; eauto.
            Search  EPP.Choreography.actors.
            eapply EPP.Shape.in_choreography_in_shape in Hinp; eauto.
            Search EPP.Shape.WellFormedChoreography.
            erewrite <- WF_preservation; eauto.
          }
          { (* Want: [C1'] =eps=> unit *)
          (* confluence result:
            We know [C1'] == unit
            and [C1']=eps=>P0''
            therefore
            P0'' == unit
          *)
            admit. (*
            eapply Equal_Equiv.
            eapply epp_unit_process; eauto.
            erewrite <- WF_preservation; eauto.
            *)
          }

        - reflexivity.


    + (* A ∉ C1 *)
      assert (Hin' : ~ Actor.FSet.In A (EPP.Choreography.actors C1')).
      {
        Search  EPP.Choreography.actors.
        intros Hin'.
        eapply step_actors_subset in Hin'; eauto.
      }
      compare_in_next; try contradiction.
      (* This is actually a no-op.. we know T!!A=∅ but it may not be the case that cfg' = cfg.
         Maybe add a step to Process.step that allows
         the quantum state to change arbitrarily at least on other qubits...
      *)
      admit.

  * Actor.simplify.
    compare_in_next; Actor.simplify.
    inversion HWT; subst; clear HWT.
    inversion H4; subst; clear H4.
    inversion H6; subst; clear H6.

    apply step_equiv_step.
    constructor; auto.
    rewrite subst_local; auto.
    autorewrite with var_db.
    Actor.simplify.

  * (* We know that A∉Actors(C1) therefore it should be the case
       that [[C1]]_A == ()
       *)
    inversion HWT; subst; clear HWT.
    assert (Hdisj : ~ Actor.FSet.In A (Choreography.Choreography.actors C1)).
    { intros Hin. apply (H0 A). Actor.simplify. }
    compare_in_next; try contradiction.

    eapply IHstep; eauto.

(*

    (* epp A C1 -eps-> () *)
    assert (HC1 : Network.Process.Equiv (EPP.Process.epp A C1 s1) (EPP.Shape.unit s1)).
    {
      eapply epp_unit_process; eauto.
    }
    erewrite epp_unit_pattern; eauto.
    2:{
      erewrite EPP.Shape.in_pat_in_shape_iff; eauto.
      erewrite EPP.Shape.in_choreography_in_shape; eauto.
    }
    erewrite EPP.Shape.of_typ_pat; eauto.
    eapply equiv_step_Proper'
      with (P1' := EPP.Process.epp A C2 s)
           (P2' := EPP.Process.epp A C2' s);
      eauto;
      try reflexivity.
    {
      rewrite HC1.
      apply LetIn_unit_equiv.
    }
    {
      rewrite HC1.
      apply LetIn_unit_equiv.
    }*)
    
  * Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
    rewrite H0. ChorEnv.simplify.

  * inversion HWT; subst; clear HWT.
    apply equiv_step_PairC1; try reflexivity.
    eapply IHstep; eauto.

  * (* Because C1 is a value, [C1]_A = Ret v1 for a value v1. *) 
    inversion HWT; subst; clear HWT.
    rename H3 into HWF1, H5 into HWF2.
    apply value_ret_value with (B := A) in HWF1; auto.
    destruct HWF1 as [v [Hv Hval]].
    eapply equiv_step_PairC2; eauto.

  * Actor.simplify.
    + (* A = B *) 
      apply step_equiv_step.
      constructor. rewrite H0.
      autorewrite with var_db. Actor.simplify.
    + (* A <> B *)
      apply step_equiv_step.
      constructor; auto. rewrite H0.
      autorewrite with var_db. Actor.simplify.
  * Actor.simplify.
    apply step_equiv_step.
    constructor; eauto; try reflexivity.
    rewrite H0. autorewrite with var_db. Actor.simplify.

Admitted.


Lemma local_step_sound_neq : forall C T ρ C' T' ρ' A,
  Choreography.step C T ρ
    Choreography.Label.Epsilon
    C' T' ρ' ->
  forall s,
  Network.Process.Equiv
    (EPP.Process.epp A C s)
    (EPP.Process.epp A C' s).
Proof.
  intros ? ? ? ? ? ? ? H.
  dependent induction H; intros; subst; simpl.
  * repeat compare_in_next.
    + (* in both *)
     rewrite IHstep; auto. reflexivity.
    + (* A ∈ C1, A ∉ C1' *)
      admit.
    + (* A ∉ C1, A ∈ C1' *) 
      exfalso.
      apply Hin.
      eapply step_actors_subset; eauto.
    + (* neither *) 
      reflexivity.
  * compare_in_next.
    + Actor.simplify.
      repeat compare_in_next.
      - (* in both *)
        apply EquivStep. constructor.
      - (* A ∈ C1, A ∉ C2 *)
        admit.
      - (* A ∉ C1, A ∈ C2 *) 
      admit.
      - (* neither *) 
        exfalso.
        Actor.simplify.
    + Actor.simplify.
      repeat compare_in_next; try contradiction.
      reflexivity. 
      
  * compare_in_next.
    { contradict Hin.
      rewrite Actor.Map.FSetProperties.empty_iff.
      auto.
    }
    reflexivity.

  * compare_in_next; auto.
    rewrite IHstep; auto. reflexivity.
  * destruct s; try reflexivity.
    rewrite IHstep; auto. reflexivity.
  * destruct s; try reflexivity.
    rewrite IHstep; auto. reflexivity.
Admitted.


Lemma epp_in_pat : forall p x A,
  Var.FSet.In x (Expr.Pattern.vars (EPP.Pattern.epp A p))
  <->
  Choreography.Pattern.in_pat A x p = true.
Proof.
    induction p; intros x A; simpl; auto.
    * Actor.Map.Tactics.reduce_eq_dec; subst; auto.
      destruct (Var.Map.FSetProofs.in_dec x (Expr.Pattern.vars t0)) as [Hin | Hin].
      + Var.simplify.
      + Var.solve.
      + simpl.
        rewrite Var.Map.FSetProperties.empty_iff.
        intuition.
    * rewrite Var.Map.FSetProperties.empty_iff.
      intuition.
    * simpl. Var.simplify.
      destruct (Choreography.Pattern.in_pat A x p1) eqn:H1.
      { simpl. rewrite <- IHp1 in H1. Var.simplify. }
      destruct (Choreography.Pattern.in_pat A x p2) eqn:H2.
      { simpl. rewrite <- IHp2 in H2. Var.simplify. }
      assert (H1' : ~ Var.FSet.In x (Expr.Pattern.vars (EPP.Pattern.epp A p1))).
      { rewrite IHp1. rewrite H1. auto. }
      assert (H2' : ~ Var.FSet.In x (Expr.Pattern.vars (EPP.Pattern.epp A p2))).
      { rewrite IHp2. rewrite H2. auto. }
      Var.solve.
Qed.


Lemma actors_subst : forall C σ,
    Choreography.actors (Choreography.subst σ C)
    = Choreography.actors C.
Proof.
    induction C; intros σ; simpl; auto;
      try rewrite IHC1;
      try rewrite IHC2;
      auto.
Qed.

(* same as subst_local *)
(*
Lemma epp_subst : forall C B σ s,
    Network.Process.Equal
      (EPP.Process.epp B (Choreography.subst σ C) s)
      (Network.Process.subst (ChorEnv.find B σ) (EPP.Process.epp B C s)).
Proof.
    induction C; intros B σ s; simpl; auto;
        try (repeat Actor.Map.Tactics.reduce_eq_dec;
             subst; auto; fail).
    * (* LetIn *)
      Search Choreography.actors Choreography.subst.

      compare_in_next;
        try rewrite actors_subst_eq in *;
        compare_in_next; try contradiction.
      + Search EPP.Process.epp Choreography.subst.
      About subst_local.
        erewrite subst_local; eauto. 
      
      rewrite IHC1, IHC2.
      rename t into p.
      apply Network.Process.CLetIn; auto;
        try reflexivity.
      apply Network.Process.substProper;
        try reflexivity.
      rewrite remove_domain_eq.
      reflexivity.

    * Actor.simplify.
    * reflexivity.

    * destruct s; try reflexivity.
      rewrite IHC1, IHC2.
      reflexivity.
    * Actor.simplify.
    * Actor.simplify.

    * 
      repeat Actor.Map.Tactics.reduce_eq_dec;
        simpl; auto;
        repeat rewrite actors_subst;
        Actor.simplify.
      {
        rewrite IHC1, IHC2.
        apply Network.Process.CSendIf; auto;
          try reflexivity.
      }
      match goal with
      | [ |- context[Actor.Map.FSetProofs.in_dec ?A ?X]] =>
        destruct (Actor.Map.FSetProofs.in_dec A X)
          as [Hin | Hin]
      end; auto.
      2:{
        rewrite subst_unit.
        reflexivity.
      }
      Actor.simplify.
      rewrite IHC1, IHC2.
      simpl.
      reflexivity.
Qed.
*)

Lemma epp_val : forall A C,
    Choreography.Val C ->
    forall s,
    Network.Process.Val (EPP.Process.epp A C s).
Proof.
    intros ? C HC.
    induction HC; intros; simpl;
      try repeat constructor; auto.
    Actor.simplify; repeat constructor; auto.
    destruct s; auto; repeat constructor; auto.
Qed.

#[global] Instance equiv_step_Proper :
  Proper (Network.Process.Equal ==> Network.Label.Equiv ==> Network.Process.Equal ==> iff) equiv_step.
Admitted.

Lemma equiv_step_delay : forall A p C1 s1 P2 l P2',
  ~ Actor.FSet.In A (Choreography.Choreography.actors C1) ->
  EPP.Shape.WellFormedPattern p s1 ->
  EPP.Shape.WellFormedChoreography C1 s1 ->

  equiv_step P2 l P2' ->
  equiv_step
    (Network.Process.LetIn (EPP.Pattern.epp A p) (EPP.Process.epp A C1 s1) P2)
    l
    (Network.Process.LetIn (EPP.Pattern.epp A p) (EPP.Process.epp A C1 s1) P2').
Proof.
    intros A p C1 s P2 l P2'.
    intros Hin Hp HWT Hequiv.

    assert (HC1 : Network.Process.Equiv (EPP.Process.epp A C1 s) (EPP.Shape.unit s)).
    {
      apply Equal_Equiv.
      eapply epp_unit_process; auto.
    }
    eapply equiv_step_LetInC2; eauto.

    eapply epp_unit_pattern; eauto.
    { erewrite EPP.Shape.in_pat_in_shape_iff; eauto.
      
      rewrite EPP.Shape.in_choreography_in_shape; eauto.
    }
Qed.

Lemma equiv_step_pair_delay : forall A C1 P2 l P2' s,
  Choreography.Val C1 ->
  EPP.Shape.WellFormedChoreography C1 s ->
  equiv_step P2 l P2' ->
  equiv_step
    (Network.Process.Pair (EPP.Process.epp A C1 s) P2)
    l
    (Network.Process.Pair (EPP.Process.epp A C1 s) P2').
Proof.
    intros.
    eapply value_ret_value with (B := A) in H; eauto.
    destruct H as [v [Hequiv Hval]].
    eapply equiv_step_PairC2; eauto.
Qed.


Lemma soundness_local : forall C A refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Label.Loc A) C' refs' cfg' ->
    forall s,
    EPP.Shape.WellFormedChoreography C s ->
    equiv_step (EPP.Process.epp A C s)
      (Network.Label.Internal (refs!!A) cfg (refs'!!A) cfg')
      (EPP.Process.epp A C' s).
Proof.
    intros ? ? ? ? ? ? ? Hstep.
    dependent induction Hstep; intros s HWT; simpl.
    * inversion HWT; subst; clear HWT.
      repeat compare_in_next.
      + (* A ∈ C1 /\ A ∈ C1' *) 
        eapply equiv_step_LetInC1; eauto; try reflexivity.
        apply IHHstep; auto.
        erewrite EPP.Shape.of_typ_pat; eauto.

      + (* A ∈ C1, A ∉ C1' *)
        Search equiv_step Network.Process.LetIn.
        (* TODO: a version of equiv_step_LetInC2 wihere P1 is equivalent to unit *)
        admit.
      + (* A ∉ C1, A ∈ C1' *)
        exfalso.
        Search EPP.Choreography.actors.
        apply Hin.
        eapply step_actors_subset; eauto.

      + (* A ∉ C1, A ∉ C1' *)
        admit (* no-op step *).

    * inversion HWT; subst; clear HWT.
      Actor.simplify.
      compare_in_next; Actor.simplify.
      rewrite subst_local; auto.
      ChorEnv.simplify.
      apply step_equiv_step.
      apply Network.Process.LetInB; simpl; auto.
      reflexivity.

    * (* DELAY *)
      inversion HWT; subst; clear HWT.
      erewrite EPP.Shape.of_typ_pat; eauto.
      compare_in_next.
      + (* A ∈ C1 *)
        exfalso.
        simpl in *.
        apply (H A).
        Actor.simplify.

      + (* A ∉ C1 *)
        eapply IHHstep; auto.
      (*
        eapply equiv_step_delay; eauto.
        { intros Hin1. apply (H A). simpl. Actor.simplify. }
         *)


    * Actor.simplify.
      rewrite H0. ChorEnv.simplify.
      apply step_equiv_step.
      constructor; auto.
    * inversion HWT; subst; clear HWT.
      apply equiv_step_PairC1; try reflexivity.
      eapply IHHstep; eauto.
    
    * inversion HWT; subst; clear HWT.
      eapply equiv_step_pair_delay; eauto.

    * rewrite H0. ChorEnv.simplify; subst.
      { apply step_equiv_step. constructor; auto. }
      { apply step_equiv_step. constructor; auto. }
    * Actor.simplify.
      rewrite H0.
      ChorEnv.simplify.
      apply step_equiv_step.
      constructor; auto;
        reflexivity.
Admitted.

Lemma soundness_send : forall C A e B refs cfg C' refs' cfg',
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    forall s,
    EPP.Shape.WellFormedChoreography C s ->
    A <> B ->
    equiv_step (EPP.Process.epp A C s) (Network.Label.Send e B) (EPP.Process.epp A C' s).
Proof.
  intros ? ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep; 
    intros s HWT Hneq; simpl.
  * inversion HWT; subst; clear HWT.
    erewrite EPP.Shape.of_typ_pat; eauto.
    repeat compare_in_next.
    - eapply equiv_step_LetInC1; eauto;
        try reflexivity.
    - admit.
    - exfalso. admit.
    - apply step_equiv_step.
      admit (* self send... *).

  * (* DELAY *)
    inversion HWT; subst; clear HWT.
    erewrite EPP.Shape.of_typ_pat; eauto.
    simpl in *.
    compare_in_next.
    - exfalso.
      specialize (H A).
      Actor.simplify. 
    - apply IHHstep; auto.

  * inversion HWT; subst; clear HWT.
    eapply equiv_step_PairC1; eauto; try reflexivity.
    
  * inversion HWT; subst; clear HWT.
    eapply equiv_step_pair_delay; eauto.
  
  * inversion HWT; subst; clear HWT.
    Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
    
Admitted.

Lemma soundness_receive : forall C A e B refs cfg C' refs' cfg',
    A <> B ->
    Choreography.step C refs cfg (Choreography.Label.Send A e B) C' refs' cfg' ->
    forall s,
    EPP.Shape.WellFormedChoreography C s ->
    equiv_step (EPP.Process.epp B C s) (Network.Label.Receive A e) (EPP.Process.epp B C' s).
Proof.
  intros ? ? ? ? ? ? ? ? ? ? Hstep.
  dependent induction Hstep; 
    intros s HWT; simpl.
  * inversion HWT; subst; clear HWT.
    erewrite EPP.Shape.of_typ_pat; eauto.
    repeat compare_in_next.
    - eapply equiv_step_LetInC1; eauto;
      try reflexivity.
    - admit.
    - exfalso. admit.
    - admit (* no-op? maybe a contradiction for B to .not occur in C1? *).
    
  * (* DELAY *)
    inversion HWT; subst; clear HWT.
    erewrite EPP.Shape.of_typ_pat; eauto.

    compare_in_next.
    - eapply equiv_step_delay; eauto.
      { intros Hin1. apply (H0 B). simpl. Actor.simplify. }
    - apply IHHstep; auto. 

  * inversion HWT; subst; clear HWT.
    eapply equiv_step_PairC1; eauto; try reflexivity.
    
  * inversion HWT; subst; clear HWT.
    eapply equiv_step_pair_delay; eauto.

  * Actor.simplify.
    apply step_equiv_step.
    constructor; auto.
Admitted.

(* TODO: move to Map.v *)
Lemma setminus_Empty_Empty : forall X A (M : Var.Map.t A),
  Var.Map.Empty M ->
  Var.Map.Empty (Var.Map.setminus X M).
Proof.
  intros X A M HM.
  unfold Var.Map.setminus.
  rewrite Var.FSet.fold_1.
  remember (Var.FSet.elements X) as ls eqn:Hls.
  clear X Hls.
  revert M HM.
  induction ls as [ | x ls]; intros; simpl; auto.
  apply IHls. Var.simplify.
Qed.

Lemma setminus_empty_empty : forall X A,
  Var.Map.Equal (Var.Map.setminus X (Var.Map.empty A))
                (Var.Map.empty A).
Proof.
  intros.
  Var.solve.
  destruct (Var.Map.FSetProofs.in_dec z X); auto.
Qed.
#[global] Hint Rewrite setminus_Empty_Empty : var_db.

Lemma expr_subst_empty :  forall e σ,
  Var.Map.Empty σ ->
  Expr.Substitution.subst σ e = e.
Proof.
  induction e; intros; simpl;
    auto;
    Var.simplify;
    try rewrite IHe;
    try rewrite IHe1;
    try rewrite IHe2;
    try rewrite IHe3;
    auto;
    Var.simplify.
  * apply setminus_Empty_Empty. Var.simplify.
Qed.

Lemma process_subst_empty :  forall P σ,
  Var.Map.Empty σ ->
  Network.Process.subst σ P = P.
Proof.
  induction P; intros; simpl; auto;
    try rewrite IHP1;
    try rewrite IHP2;
    try rewrite expr_subst_empty; auto.
  * Var.simplify.
    Var.solve.
    destruct (Var.Map.FSetProofs.in_dec z (Expr.Pattern.vars t)); auto.
Qed.

Lemma epp_step_equiv : forall C refs cfg l C' refs' cfg' D,
  Choreography.step C refs cfg l C' refs' cfg' ->
  ~ Actor.FSet.In D (Choreography.Label.actors l) ->
  forall s, EPP.Shape.WellFormedChoreography C s ->
  Network.Process.Equiv
      (EPP.Process.epp D C s)
      (EPP.Process.epp D C' s).
Proof.
  intros ? ? ? ? ? ? ? ? Hstep Hin ? HWT.
  dependent induction Hstep; subst; simpl in *;
    try (Actor.simplify; fail);
    inversion HWT; subst; clear HWT.
  * repeat compare_in_next.
    - rewrite IHHstep; eauto. reflexivity.
      erewrite EPP.Shape.of_typ_pat; eauto.
    - admit.
    - admit.
    - reflexivity. 
  * Actor.simplify.
    inversion H4; subst; clear H4.
    inversion H6; subst; clear H6.
    compare_in_next; Actor.simplify.
    transitivity (EPP.Process.epp D C s).
    2:{
      apply Equal_Equiv.
      rewrite subst_local; auto.
      ChorEnv.simplify.
      rewrite process_subst_empty; auto with var_db.
      reflexivity.
    }
    reflexivity.

  * inversion H7; subst; clear H7.
    inversion H5; subst; clear H5.
    compare_in_next; Actor.simplify.
    + repeat compare_in_next.
      - apply EquivStep. constructor.
      - etransitivity.
        { apply EquivStep. constructor. }
        f_equiv.
        eapply LetIn_unit_equiv'; eauto.
        {
          eapply epp_unit_pattern; eauto.
          Search Choreography.Pattern.actors EPP.Shape.actors.
          rewrite EPP.Shape.in_pat_in_shape_iff; eauto.
          admit (* true *).
        }
        {
          admit (* true *).
        }
      - admit.
      - admit (* true *).
    + repeat compare_in_next; try contradiction.
      reflexivity. 
  * compare_in_next; Actor.simplify.
  * compare_in_next.
    { rewrite IHHstep; eauto. reflexivity. }
    { rewrite IHHstep; eauto. reflexivity. }

  * constructor; try reflexivity.
    eapply IHHstep; eauto.
  * constructor; try reflexivity. 
    eapply IHHstep; eauto.
  * Actor.simplify.
  * rewrite H0 in Hin; clear X H0.
    Actor.simplify.
    compare_in_next.
    { (* contradiction *)
      exfalso.
      apply H0.
      split; auto.
      Actor.simplify.
    }
    Actor.simplify.
    (* Since D∉C1, [C1]_D == unit_process
       same for [C2]_D
    *)
    assert (HC1 : Network.Process.Equal (EPP.Process.epp D C1 s) (EPP.Shape.unit s)).
    { 
      eapply epp_unit_process; eauto.
    } 
    assert (HC2 : Network.Process.Equal (EPP.Process.epp D C2 s) (EPP.Shape.unit s)).
    { 
      eapply epp_unit_process; eauto.
    }
    destruct b; apply Equal_Equiv.
    { rewrite HC1. reflexivity. }
    { rewrite HC2. reflexivity. }
Admitted.


Definition network_equiv N N' := forall A P P',
  Actor.Map.MapsTo A P N ->
  Actor.Map.MapsTo A P' N' ->
  (* domains also need to be equal *)
  Network.Process.Equiv P P'.


Definition network_equiv_step N1 refs1 cfg1 l N2 refs2 cfg2 :=
  exists N1' N2',
    network_equiv N1 N1'
    /\
    Network.Network.step N1' refs1 cfg1 l N2' refs2 cfg2
    /\
    network_equiv N2 N2'.


Lemma step_send_state : forall C refs cfg A e B C' refs' cfg',
  Choreography.step C refs cfg
      (Choreography.Label.Send A e B)
      C' refs' cfg' ->
  Expr.Val e /\ ChorEnv.Equal refs' refs /\ cfg' = cfg.
Admitted.

Lemma network_soundness_send : forall C refs cfg A e B C' refs' cfg' N,
  A <> B ->
  Choreography.step C refs cfg
      (Choreography.Label.Send A e B)
      C' refs' cfg' ->
  forall s, EPP.Shape.WellFormedChoreography C s ->
  EPP.Network.EPP_N s C N -> (* ∀ D, [C]_D -eps-> N[D] *)
  forall N', N' = (Actor.Map.add A (EPP.Process.epp A C' s)
         (Actor.Map.add B (EPP.Process.epp B C' s)
         N)) ->
  network_equiv_step N refs cfg
                    (Choreography.Label.Send A e B)
                    N' refs' cfg'
  (* N -eps-> N0 -send-> N0'
     N' -eps-> N0'
  *).
Proof.
  intros ? ? ? ? ? ? ? ? ? ?.
  intros Hneq Hstep.
  intros ? HWT HC.
  intros; subst.

  (* We know [C]_A -Send-> [C']_A *)
  assert (Hsend :
          equiv_step (EPP.Process.epp A C s)
                     (Network.Label.Send e B)
                     (EPP.Process.epp A C' s)).
  { eapply soundness_send; eauto. }
  (* [C]_B -Recv-> [C']_B *)
  assert (Hrecv :
          equiv_step (EPP.Process.epp B C s)
                     (Network.Label.Receive A e)
                     (EPP.Process.epp B C' s)).
  { eapply soundness_receive; eauto. }
  (* [C]_D -eps-> [C']_D *)
  assert (Hother : forall D, D <> A -> D <> B ->
            Network.Process.Equiv (EPP.Process.epp D C s)
                                  (EPP.Process.epp D C' s)).
  { intros. eapply epp_step_equiv; eauto.
    simpl. Actor.simplify.
  }

  (*  N[D] -eps-> [C]_D *)
  rewrite Proofs.EPP_N_spec in HC.

  admit (* TODO *).
(*
  (* N[A] -eps-> [C]_A -Send-> [C']_A *)
  (* N[B] -eps-> [C]_B -Recv-> [C']_B *)
  (* N[D] -eps-> [C']_D *)
  (* Thus EPP_N C' (N[A ↦ [C']_A][B ↦ [C']_B])*)


  destruct Hsend as [PA [PA' [HPA [Hsend HPA']]]].
  destruct Hrecv as [PB [PB' [HPB [Hrecv HPB']]]].

  exists (Actor.Map.add A PA (Actor.Map.add B PB N)).
  exists (Actor.Map.add A PA' (Actor.Map.add B PB' N)).
  repeat split.
  { (* N == N[A ↦ PA, B ↦ PB ]*)
    admit (* true *).
  }
  2:{ (* N[A ↦ [C']_A,B ↦ [C']_B] == N[A ↦ PA', B ↦ PB']*)
    admit. (* true *)
  }

  edestruct (step_send_state)
    as [Hval [Hrefs Hcfg]]; eauto.

  eapply Network.Network.Send; eauto;
    Actor.solve.
*)
Admitted.
  

Theorem soundness : forall l C C' refs cfg refs' cfg',
    Choreography.step C refs cfg l C' refs' cfg' ->
    forall s, EPP.Shape.WellFormedChoreography C s ->
    forall N,
      (forall D, Actor.FSet.In D (Choreography.Label.actors l) -> Actor.Map.In D N) ->
      EPP.Network.EPP_N s C N ->
    exists N', network_equiv_step N refs cfg l N' refs' cfg'
              /\ EPP.Network.EPP_N s C'  N'.
Proof.
  destruct l as [A e B | | | | ];
    intros ? ? ? ? ? ? Hstep s HWT ? Hin HEPP_N.
  * (* Send *)
    Actor.Map.Tactics.compare A B.
    { (* self-send *) admit. }
    exists (Actor.Map.add A (EPP.Process.epp A C' s) (Actor.Map.add B (EPP.Process.epp B C' s) N)).
    split.
    2:{
      apply Proofs.EPP_N_spec.
      intros D PD HD.
      Actor.simplify.
      destruct HD as [[? ?] | HD]; subst; 
        try reflexivity.
      destruct HD as [? [[? ?] | [? HD]]]; subst;
        try reflexivity.
      (* D <> A and D <> B so [C']_D = [C]_D *)
      rewrite Network.Proofs.EPP_N_spec in HEPP_N.
      erewrite HEPP_N; eauto.
      eapply epp_step_equiv; eauto.
      { simpl. Actor.simplify. }
    }

    eapply network_soundness_send; eauto.


  * admit.
  * admit.
  * admit.
  * admit. 

Admitted.