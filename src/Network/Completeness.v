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
Require Import Stdlib.Program.Equality.

Module Label := Choreography.Label.
Module Choreography := Choreography.Choreography.

From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Require Import Stdlib.Structures.Equalities.
Import Actor.Map.Tactics.
From Qoreo.Network Require Import Network EPP Proofs.
From Qoreo.Network Require ProcessProofs.

Import ChorEnv.Notation.


Lemma completeness_internal : forall D0 C P,
    EPP.Process.EPP D0 C P ->
    forall T τ, Choreography.WellTyped ChorEnv.empty ChorEnv.empty T C τ ->
    forall Θ ρ Θ' ρ' P',
      Process.step P (Process.Label.Internal Θ ρ Θ' ρ') P' ->
      Var.Map.Equal (T !! D0) Θ ->

    exists C' T' ρ',
      (Choreography.step C T ρ (Choreography.Label.Loc D0) C' T' ρ' /\
      EPP.Label.EPP D0 T ρ T' ρ' (Choreography.Label.Loc D0) (Process.Label.Internal Θ ρ Θ' ρ'))
      .
Proof.
  intros ? ? ? HEPP.
  induction HEPP; intros T τ HWT Θ ρ Θ' ρ' P' Hstep HΘ;
    inversion HWT; subst; clear HWT;
    try (ProcessProofs.inversion_step; fail).
  * (* e' -> e'0 *)
    ProcessProofs.inversion_step.
    exists (Choreography.Loc B e'0).
    exists (Actor.Map.add B Θ' T). exists ρ'.
    split.
    {
      apply Choreography.LocC with (ThetaA' := Θ');
        ChorEnv.simplify.
    }
    {
      constructor; auto. reflexivity.
    }

  * (* Pairs *)
    ProcessProofs.inversion_step.
    + (* PairC1 *) 
      edestruct IHHEPP1 as [C1' [T' [cfg' [IH IHl]]]];
        eauto.
      (* Well-typed weakening of T... *) admit.
      exists (Choreography.Pair C1' C2).
      exists T'; exists cfg'.
      split; auto.
      apply Choreography.PairC1; auto.
    + (* PairC2 *) 
      edestruct IHHEPP2 as [C2' [T' [cfg' [IH IHl]]]];
        eauto.
      (* Well-typed weakening of T... *) admit.
      exists (Choreography.Pair C1 C2').
      exists T'; exists cfg'.
      split; auto.
      apply Choreography.PairC2; auto.
      {
        admit (* either C1 is a value OR we can use PairDelay rule.
          Need to add a PairDelay rule. *).
      }

  * (* LetIn *)
    ProcessProofs.inversion_step.
    + (* LetInC1 *) 
      edestruct IHHEPP1 as [C1' [T' [ρ0' [IH IHl]]]];
        eauto.
      admit (* weakening *).
      exists (Choreography.LetIn p C1' C2).
      exists T'; exists ρ0'.
      split; auto.
      apply Choreography.LetInC; auto.
    + (* Lemma: [C1]=Ret v implies let p = C1 in C2 => something *)
      admit.
  * (* delay *)
      edestruct IHHEPP as [C2' [T' [ρ0' [IH IHl]]]];
        eauto.
      admit.
      exists (Choreography.LetIn p C1 C2').
      exists T'; exists ρ0'.
      split; auto.
      apply Choreography.LetInDelay; auto.
      { admit (*true??*). }
  * inversion Hstep; subst; clear Hstep.
      exists (Choreography.Send D0 e' B').
      exists (Actor.Map.add D0 Θ' T). exists ρ'.
      split.
      {
        apply Choreography.SendC with (ThetaA' := Θ');
          ChorEnv.simplify.
      }
      {
        constructor; auto.
        reflexivity.
      }
  * (* SendC *)
      ProcessProofs.inversion_step.
      exists (Choreography.Send D0 e' D0).
      exists (Actor.Map.add D0 Θ' T). exists ρ'.
      split.
      {
        apply Choreography.SendC with (ThetaA' := Θ');
          ChorEnv.simplify.
      }
      {
        constructor; auto.
        reflexivity.
      }
    
  * (* SendIf *)
    inversion Hstep; subst; clear Hstep.
    exists (Choreography.If B e'0 C1 C2).
    exists (Actor.Map.add B Θ' T).
    exists ρ'.
    split.
    {
      apply Choreography.IfC with (ThetaA' := Θ');
        try reflexivity.
      { rewrite HΘ. auto. }
    }
    {
      constructor; auto. reflexivity.
    }

Admitted.

(* TODO: add to Actor.v or whatever *)
#[global] Hint Rewrite Actor.Map.FSetProperties.empty_iff : actor_db.

Lemma EPP_unit_inversion : forall C D s,
      Shape.Choreography.WellFormed C s ->
      EPP.Process.EPP D C Process.Unit ->
      ~ Actor.FSet.In D (Choreography.actors C).
Proof.
  induction C; intros D s HWF HEPP;
    inversion HEPP; subst; clear HEPP;
    inversion HWF; subst; clear HWF;
    simpl in *; Actor.simplify.
  * split; auto.
    { erewrite Shape.Pattern.wf_actors; eauto.
      erewrite Shape.Choreography.wf_actors; eauto.
    }
    intros [Hin | Hin]; try contradiction.
    eapply IHC2 in Hin; eauto.
  * rewrite H4 in H5.
    Actor.simplify.
Qed.

Lemma EPP_pair_inversion : forall C D P1 P2,
      EPP.Process.EPP D C (Process.Pair P1 P2) ->
      exists s1 s2,
        Shape.Choreography.WellFormed C (Shape.Pair s1 s2).
Proof.
Admitted.


Lemma completeness_epsilon : forall  C D0 P,
    EPP.Process.EPP D0 C P ->
    forall T τ, Choreography.WellTyped ChorEnv.empty ChorEnv.empty T C τ ->
    forall Θ ρ P',
      Process.step P Process.Label.Epsilon P' ->
      Var.Map.Equal (T !! D0) Θ ->

    exists C',
      Choreography.step C T ρ Choreography.Label.Epsilon C' T ρ.
Proof.
  induction C
    as [p C1 IHC1 C2 IHC2 | A e | | C1  IHC1 C2 IHC2 | A e B | A B | A e tgts C1 C2];
    intros D0 P HEPP T τ HWT Θ ρ P' Hstep HΘ;
    try (inversion HEPP; subst; clear HEPP;
          ProcessProofs.inversion_step;
          ProcessProofs.inversion_epsilon;
          fail).
  * (* LetIn *)
    inversion HWT; subst; clear HWT.
    inversion HEPP; subst; clear HEPP.
    2:{
      edestruct IHC2 as [C2' IH]; eauto.
      { admit (* weakening *). }
      exists (Choreography.LetIn p C1 C2').
      apply Choreography.LetInDelay; eauto.
      simpl; intros Z; Actor.simplify.
    }

    ProcessProofs.inversion_step;
        ProcessProofs.inversion_epsilon.
    
    + edestruct IHC1 as [C1' IH]; eauto.
      { admit (* weakening *). }
      exists (Choreography.LetIn p C1' C2).
      apply Choreography.LetInC; eauto.
    + (* contradiction: [C1]_D0 = unit but D0 ∈ C1 *) exfalso.
      eapply EPP_unit_inversion in H8; eauto.
      eapply Shape.Choreography.well_typed_well_formed; eauto.

    + (* p must be a pair shape. *)
      assert (Hpair : exists p1 p2, p = Choreography.Pattern.Pair p1 p2).
      {
        rename H8 into HEPP1.
        apply EPP_pair_inversion in HEPP1.
        destruct HEPP1 as [s1 [s2 HWF]].
        (* adjust typing relation *)
        repeat match goal with
        | [ H : Choreography.Pattern.Extends _ _ _ _ _ _ |- _ ] =>
          destruct H
        | [ H : Choreography.WellTyped _ _ _ _ _ |- _ ] =>
          apply Shape.Choreography.well_typed_well_formed in H
        | [ H : Choreography.Pattern.WellTyped _ _ _ _ |- _ ] =>
          apply Shape.Pattern.well_typed_well_formed in H
        end.
        assert (Heq : Shape.Typ.shape tau = Shape.Pair s1 s2).
        { eapply Shape.Choreography.wf_injective; eauto. }
        rewrite Heq in *.
        (* p must be a pair *)
        inversion H; subst; clear H.
        eexists; eexists; reflexivity.
      }
      destruct Hpair as [p01 [p02 ?]]; subst.
      admit (* I think we need a lemma for this. *).


  * inversion HEPP; subst; clear HEPP.
    inversion HWT; subst; clear HWT.
    ProcessProofs.inversion_step;
        ProcessProofs.inversion_epsilon.
    + edestruct IHC1 as [C1' IH]; eauto.
      { admit (* weakening *). }
      exists (Choreography.Pair C1' C2).
      apply Choreography.PairC1; eauto.
    + edestruct IHC2 as [C2' IH]; eauto.
      { admit (* weakening *). }
      exists (Choreography.Pair C1 C2').
      apply Choreography.PairC2; eauto.
      admit (* lemma or pair-delay *).
Admitted.


Lemma completeness_local : forall C,
    forall P l0 P',
    Process.step P l0 P' ->

    forall s,
      Shape.Choreography.WellFormed C s ->

      forall D0, EPP.Process.EPP D0 C P ->

    exists C' l T ρ T' ρ',
      Choreography.step C T ρ l C' T' ρ' /\
      EPP.Label.epp D0 T ρ T' ρ' l = Some l0.
       
Proof.
  
  intros ? ? ? Hstep;
    induction Hstep; subst; intros C s HWF D0 HEPP.
  * (* Ret context *)
    dependent induction HEPP; subst; 
      inversion HWF; subst; clear HWF;
      ProcessProofs.inversion_step.
    + exists (Choreography.Loc B e').
      exists (Choreography.Label.Loc B).
      exists (Actor.Map.singleton B T);
      exists cfg.
      exists (Actor.Map.singleton B T');
      exists cfg'.
      split; simpl.
      2:{ Actor.simplify. admit (* true, up to equivalence of maps *). }
      econstructor; eauto.
      { ChorEnv.simplify. eauto. }
      { intros D0. ChorEnv.simplify. }
    + destruct (IHHEPP e) as [C2' [l' [T0 [ρ0 [T0' [ρ0' [Hl Hstep]]]]]]];
        auto.
      exists (Choreography.LetIn p C1 C2').
      exists l'.
      exists T0. exists ρ0. exists T0'. exists ρ0'.
      split; auto.
      econstructor; auto.
      admit (* not quite sure why this is true... might need a lemma or a stronger theorem statement *).

    + (* self-send *)
      exists (Choreography.Send D0 e' D0).
      exists (Choreography.Label.Loc D0).
      exists (Actor.Map.singleton D0 T);
      exists cfg;
      exists (Actor.Map.singleton D0 T');
      exists cfg'.
      split; simpl.
      2:{ Actor.simplify. admit (* true, up to equivalence of maps *). }
      econstructor; eauto.
      { ChorEnv.simplify. eauto. }
      { intros D0'. ChorEnv.simplify. }
      
  * (* P = let p = P1 in P2
       with LetInC : P1 -l-> P1' *)
    inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step.
    + (* C = let p = C1 in C2 *)
      inversion HWF; subst; clear HWF.
      edestruct (IHHstep C1) as [C1' [l0 [T [ρ [T' [ρ' [IH IHl]]]]]]];
        eauto.
      exists (Choreography.LetIn p C1' C2).
      exists l0.
      exists T. exists ρ. exists T'. exists ρ'.
      split; auto.
      constructor; auto.
    + (* Maybe it's better to do induction on HEPP? *)
      inversion HWF; subst; clear HWF.
      admit.
    + (* If delay *)
      admit.

  *


      exists (Choreography.Send D0 )
      split.
      2:{ eapply Choreography.SendC; eauto.

      } 
      exists (Choreography.LetIn p C1 (Choreography.Loc D0 e')).
      exists (Choreography.Label.Loc D0).
      eexists. exists cfg. eexists. exists cfg'.
      split.
      2:{
        apply Choreography.LetInDelay.
        admit (*?*).
      }
    + inversion H.
    +  
    Print Label.epp. 

Admitted.



Print Process.step.
Print EPP.Process.epp.
(* This relation holds iff [C]_A -l0-> P' *)
(* Maybe: a version for [C]_A =eps=> P -l0-> P' ? *)
Inductive EPPStep : Choreography.t -> Shape.t -> Actor.t ->
                    Process.Label.t -> Process.t -> Prop :=
| LocEPP : forall e Θ ρ e' Θ' ρ' A,
  Expr.step e Θ ρ e' Θ' ρ' ->
  EPPStep (Choreography.Loc A e) (Shape.Loc A) A
          (Process.Label.Internal Θ ρ Θ' ρ')
          (Process.Ret e')
| DelayEPP : forall A p C1 C2 s l0 P,
  ~ Actor.FSet.In A (Choreography.actors C1) ->
  EPPStep C2 s A l0 P ->
  EPPStep (Choreography.LetIn p C1 C2) s A l0 P

| LetInCEPP :
  (* When is [C]_A = let p' = P1 in P2 ? 
     If C = let p = C1 in C2
     where [p]_A = p' and [C1]_A = P1 and [C2]_A = P2
   *)
  Process.Equal (EPP.Process.epp C2 s )
  EPPStep (Choreography.LetIn p C1 C2) s A
          l0
          (Process.LetIn p' P1 P2)
.

Lemma EPPStep_implies_step : forall C s A l0 P,
  EPPStep C s A l0 P ->
  Process.step (EPP.Process.epp A C s) l0 P.
Admitted.
Lemma step_implies_EPPStep : forall C s A l0 P,
  Process.step (EPP.Process.epp A C s) l0 P ->
  EPPStep C s A l0 P.
Admitted.

(* TODO: separate into cases like we did in soundness... *)



Lemma completeness_local : forall G D T C tau,
    Choreography.WellTyped G D T C tau ->
    forall s, s = Shape.Typ.shape tau ->
    forall Θ ρ Θ' ρ' P' A,
    Process.step
          (EPP.Process.epp A C s)
          (Process.Label.Internal Θ ρ Θ' ρ')
          P' ->
    Var.Map.Equal (T !! A) Θ ->
    ChorEnv.WellScoped T ρ ->

    (* one of two options: *)
    (* either C -A-> C' such that [C']_A == P' *)
    (* or C -eps-> C',
           in which case [C']_A == [C]_A *)
    exists C' T' ρ',
      ( Choreography.step C T ρ (Label.Loc A) C' T' ρ'
        /\ 
        Network.Process.Epsilon (EPP.Process.epp A C' s) P'
      )
      \/
      ( Choreography.step C T ρ
          (Choreography.Label.Epsilon)
          C' T' ρ'
        /\
        Network.Process.Epsilon
          (EPP.Process.epp A C s)
          (EPP.Process.epp A C' s)
      ).
Proof.
    intros ? ? ? ? ? HWT.
    induction HWT;
      intros s Hs Θ ρ Θ' ρ' P' A0 Hstep HT HWS;
      simpl in *.
    * (* LetIn *)
      Actor.Map.Tactics.compare_in_next.
      2:{ (* A0 ∉ C1 *)
        apply IHHWT2 in Hstep; auto.
        2:{
          ChorEnv.specialize_with A0.
          Var.Map.Tactics.reflect_partition.
          rewrite Heq.
          assert (Var.Map.Empty (T1 !! A0)).
          admit (* because A0 ∉ C1 *).
          Var.simplify.
          rewrite H0. Var.simplify.
        }
        2:{ admit (* true; lemma *). }
        destruct Hstep as [C2' [T2' [ρ0' Hstep]]].
        destruct Hstep as [[Hstep Heps] | [Hstep Heps]].
        + exists (Choreography.Choreography.LetIn p C1 C2').
          (* not T2' here, should be some broader T' *)
          exists T2', ρ0'.
          left.
          split.
          2:{ simpl.
            Actor.Map.Tactics.compare_in_next;
              try contradiction.
            auto.
          }
          constructor; auto.
          2:{ simpl; Actor.simplify.
            intros B. Actor.simplify.
            intros [? Hin']; subst; contradiction.
          }
          admit (*almost, up to a weakening of contexts *).

        + exists (Choreography.Choreography.LetIn p C1 C2').
          (* not T2' here, should be some broader T' *)
          exists T2', ρ0'.
          right.
          split.
          2:{
            simpl.
            Actor.Map.Tactics.compare_in_next;
              try contradiction.
            auto.
          }
          constructor.
          2:{ simpl. intros D0. Actor.simplify.
            Actor.solve.
            admit (* contradiction *).
          }
          admit (* almost up to T2 vs T difference *).
      }
      (* A0 ∈ C1 *)
      
      (* inversion on Hstep *)

      inversion Hstep; subst; clear Hstep.
      + (* LetInC *)
        rename H9 into HP2'.
        rename H8 into HstepC1.
        apply IHHWT1 in HstepC1; auto.
        2:{ admit (* true *). }
        2:{ admit (*?*). }
        2:{ admit (* true *). }
        destruct HstepC1 as [C1' [T1' [ρ'' Hstep1]]].
        admit.

      + (* LetInB *)
        (* By choreography progess (add well-typed assumption),
           either C1 is a value, or it can take a step.
           If C1 is a value, then (LetIn p C1 C2 -> something via an epsilon rule.
           Otherwise, suppose C1 -l-> C1'. Then it cannot be the case that A0 ∈ l because otherwise it would not be the case that 
           [[C1]]_A0 is a value. Thus by the soundness lemma, [[C1]]_A0 == [[C1']]_A0
        *)
        simpl in *.
      
        admit.

    * 
      Actor.Map.Tactics.compare A0 A;
        ProcessProofs.inversion_step.

      (* e -> e' *)
      exists (Choreography.Loc A0 e').
      exists (Actor.Map.add A0 Θ' T).
      exists ρ'.
      left.
      split.
      { eapply Choreography.LocC; eauto.
        2:{ reflexivity. }
        rewrite HT; auto.
      }
      {
        simpl. Actor.simplify.
      }

    * (* Unit *) 
      ProcessProofs.inversion_step.
    * (* Pair *)
      destruct s;
        ProcessProofs.inversion_step.
      inversion Hstep; subst; clear Hstep.
      + (* C1 *)
        apply IHHWT1 in H3.
        2:{ admit (* true? *). }
        2:{ admit (* true? *). }
        2:{ admit (* true *). }
        destruct H3 as [C1' [T1' [ρ1' IH]]].
        admit.
      + (* C2 *)
        admit (* same as C1 *).
      + (* epsilon step *)
        exists (Choreography.Loc A0 (Expr.Pair v1 v2)).
        exists T.
        exists ρ.
        right.
        split.
        admit (* actually need something else since [C1]_A0 might not LITERALLY be Loc A0 v1 etc *).
        {
          simpl. Actor.simplify.
          apply Process.Cong.CBase.
          repeat constructor.
        }


    * (* Bang *)
      Actor.Map.Tactics.compare A0 A;
      Actor.Map.Tactics.compare A0 B.
      {
        inversion Hstep; subst; clear Hstep.
        exists (Choreography.Label.Loc A0).
        exists (Choreography.Send A0 e' A0).
        exists (Actor.Map.add A0 Θ' T).
        exists ρ'.
        split.
        { eapply Choreography.SendC; eauto.
            rewrite HT. eauto.
            reflexivity.
        }
        left. split; auto. simpl. Actor.simplify.
      }
      { inversion Hstep; subst; clear Hstep.
        exists (Choreography.Label.Loc A0).
        exists (Choreography.Send A0 e' B).
        exists (Actor.Map.add A0 Θ' T).
        exists ρ'.
        split.
        { eapply Choreography.SendC; eauto.
            rewrite HT. eauto.
            reflexivity.
        }
        left. split; auto. simpl. Actor.simplify.
      }
      { inversion Hstep. }
      { inversion Hstep. }

    * (* EPR *)
      Actor.Map.Tactics.compare A0 A;
      Actor.Map.Tactics.compare A0 B;
      subst;
      repeat match goal with
      | [ Hstep : Process.step _ _ _ |- _] =>
        inversion Hstep; subst; clear Hstep
      end.

      (* self-EPR *)
      admit.

    * Actor.Map.Tactics.compare A0 A.
      {
        inversion Hstep; subst; clear Hstep.
        exists (Label.Loc A0).
        exists (Choreography.If A0 e' C1 C2).
        eexists. exists ρ'.
        split.
        { eapply Choreography.IfC; eauto.
          admit. reflexivity.
        }
        left. split; auto.
        simpl. Actor.simplify.
      }
      destruct (Actor.Map.FSetProofs.in_dec A0
                  (Actor.FSet.remove A (Actor.FSet.union (Choreography.actors C1)
                                    (Choreography.actors C2))))
            as [Hin | Hin].
      { inversion Hstep. }
      {
        exfalso.
        (* (epp A0 C1) will only possibly take a step as a
           unit-equivalence... *)
        admit.
      }


Admitted.


Lemma completeness : forall N T ρ l N' T' ρ',
  Network.step N T ρ l N' T' ρ' ->
  forall C s,
      Shape.Choreography.WellFormed C s ->
      EPP.Network.EPP_N s C N ->
  exists C',
    Choreography.step C T ρ l C' T' ρ' 
    /\
    EPP.Network.EPP_N s C' N'.
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  induction Hstep;
    intros C s HWF HEPP_N.
  * (* internal step *)
    rewrite Proofs.EPP_N_spec in HEPP_N.
    apply HEPP_N in H.
    (* Claim: 
       Because P =eps=> [C]_A 
       and P -internal-> P'
       therefore exists P0',
       [C]_A -internal-> P0'
       and P' =eps=> P0'
    *)
    (* Claim:
      If [C]_A -internal-> P'
      then exists C',
      C -A-> C' /\ P' =eps=> [C']_A (or equals?)
    *)
    admit.
  * (* send *) admit.
  * (* EPR *)  admit.
  * (* SendIf *)  admit.
Admitted.

(*From Qoreo.Network Require Import Soundness.*)

(*
Lemma step_epp_eq : forall C T ρ l C' T' ρ',
    Choreography.step C T ρ l C' T' ρ' ->
    forall A,
    ~ Actor.FSet.In A (Label.actors l) ->
    epp A C' = epp A C (* /\ Var.Map.Equal (T'!!A) (T!!A).*).
Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep; intros A0 HA0;
      subst; simpl in *; auto;
      try rewrite IHHstep; auto.
    * (* LetVar *)
      rewrite epp_subst.
      Actor.simplify. 
      admit (* not equal, but equivalent up to letunit *).
    * (* LetBang *) 
      rewrite epp_subst.
      Actor.simplify. 
      admit (* not equal, but equivalent up to letunit *).
    * (* LetPairVar *) admit.
    * (* LetPair *)
      admit (* not equal, but equivalent *).
    * (* LetUnit *) admit (* again *).
    * Actor.simplify.
    * Actor.simplify.
    * Actor.simplify.
    * Actor.simplify.
    * Actor.simplify.
    * Actor.simplify.
      destruct (Actor.Map.FSetProofs.in_dec A0
                    (Actor.FSet.union (Choreography.actors C1)
                                      (Choreography.actors C2)))
        as [Hin | Hin].
      {
        (* contradiction *)
        contradict H2.
        rewrite H0.
        Actor.simplify.
      }
      (* need to also know that C1 and C2 have the same type;
         if A0 is not in either of them,
         then epp A0 C1 = epp A0 C2. *)
      admit.
Admitted.
*)

(*
#[global] Instance PairProper : Proper (Process.Equiv ==> Process.Equiv ==> Process.Equiv) Process.Pair.
Admitted.


Lemma send_completeness : forall C A B v PA' PB' T ρ,
    A <> B ->
    Process.step (EPP.Process.epp A C) (Process.Label.Send v B) PA' ->
    Process.step (EPP.Process.epp B C) (Process.Label.Receive A v) PB' ->
    exists C',
        (forall D, EPP.Process.epp D C' = if Actor.eq_dec D A then PA' else if Actor.eq_dec D B then PB' else EPP.Process.epp D C)
        /\ Choreography.step C T ρ (Choreography.Label.Send A v B) C' T ρ.
Proof.
    induction C; intros A B v PA' PB' T ρ ? HstepA HstepB;
      simpl in *.
    * inversion HstepA; subst; clear HstepA.
      inversion HstepB; subst; clear HstepB.
      edestruct IHC1 with (T := T) (ρ := ρ)
        as [C1' [HP Hstep']];
        eauto; subst.
      exists (Choreography.LetIn t C1' C2).
      repeat split; simpl; subst; auto.
      2:{ apply Choreography.LetInC; auto. }
      {
        intros D. rewrite HP.
        Actor.simplify.
      }

    * repeat Actor.Map.Tactics.reduce_eq_dec;
      inversion HstepA; subst; clear HstepA.
    * inversion HstepA.
    * (* Pair *) admit.
    * (* Send *)
      repeat Actor.Map.Tactics.reduce_eq_dec;
      try (inversion HstepA; fail);
      try (inversion HstepB; fail).
      inversion HstepA; subst; clear HstepA.
      inversion HstepB; subst; clear HstepB.
      exists (Choreography.Loc B v).
      repeat split; simpl; Actor.simplify; auto.
      2:{ apply Choreography.SendB; auto. reflexivity. }
      { intros D. Actor.simplify. }

    * (* EPR *) 
      repeat Actor.Map.Tactics.reduce_eq_dec;
      repeat match goal with
      | [ H : Process.step _ _ _ |- _ ] => inversion H; subst; clear H
      end.

    * (* If *) 
      repeat Actor.Map.Tactics.reduce_eq_dec.
      inversion HstepB.
      inversion HstepA.
      destruct (Actor.Map.FSetProofs.in_dec A
                  (Actor.FSet.remove t (Actor.FSet.union (Choreography.actors C1)
                                    (Choreography.actors C2))))
        as [Hin | Hin].
      { inversion HstepA. }
      destruct (Actor.Map.FSetProofs.in_dec B
                  (Actor.FSet.remove t (Actor.FSet.union (Choreography.actors C1)
                                    (Choreography.actors C2))))
        as [Hin' | Hin'].
      inversion HstepB.
      edestruct IHC1 with (T := T) (ρ := ρ) (A := A) (B := B); eauto.
      admit (* no this is not right. It's a problem with epp for if *).

Admitted.


Theorem completeness : forall N T ρ l N' T' ρ',

    Network.step N T ρ l N' T' ρ' ->

    forall C,
    EPP.Network.EPP_N C N ->
    (forall D, Actor.FSet.In D (Choreography.actors C) -> Actor.Map.In D N) ->
    exists C', EPP.Network.EPP_N C' N' /\
                Choreography.step C T ρ l C' T' ρ' /\
                (forall D, Actor.FSet.In D (Choreography.actors C') -> Actor.Map.In D N').
Proof.
    intros ? ? ? ? ? ? ? Hstep.
    induction Hstep; intros ? HEPP Hin.
    * (* Internal *) admit (* need to restate lemma *).
    * (* Send *)
      subst.
      edestruct send_completeness
        with (A := A) (B := B) (T := refs) (ρ := cfg)
        as [C' [HP Hstep']]; eauto.
      { (* what if A = B? this should be impossible, process.step should be deterministic-ish *) admit. }

      + rewrite EPP_N_spec in HEPP.
        erewrite HEPP; eauto.
      
      + rewrite EPP_N_spec in HEPP.
        erewrite HEPP; eauto.

      + subst.
        exists C'.
        repeat split; auto.
        { rewrite H4. rewrite EPP_N_spec.
          intros D PD HD.
          rewrite HP.
          Actor.Map.Tactics.compare A D;
            [Actor.simplify | ].
          Actor.Map.Tactics.compare B D;
            [Actor.simplify | ].
          Actor.simplify.
          rewrite EPP_N_spec in HEPP.
          apply HEPP.
          tauto.
        }
        { rewrite H5. auto. }
        { (* actors C = actors C *) admit. }
      
    * (* EPR *) 
      admit.
    * (* If *) admit.
Admitted.
*)