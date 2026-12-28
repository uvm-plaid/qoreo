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
From Qoreo.Network Require Import Network EPP Proofs EPPProofs.
From Qoreo.Network Require ProcessProofs Soundness (* probably don't need soundness, only some lemmas *).

Import ChorEnv.Notation.


Lemma completeness_internal : forall D0 C P,
    EPP.Process.EPP D0 C P ->
    forall T τ, Choreography.WellTyped ChorEnv.empty ChorEnv.empty T C τ ->
    forall Θ ρ Θ' ρ' P',
      Process.step P (Process.Label.Internal Θ ρ Θ' ρ') P' ->
      

    forall T',
      Var.Map.Equal (T !! D0) Θ ->
      ChorEnv.Equal T' (Actor.Map.add D0 Θ' T) ->

    exists C',
      (Choreography.step C T ρ (Choreography.Label.Loc D0) C' T' ρ' /\
      EPP.Label.EPP D0 T ρ T' ρ' (Choreography.Label.Loc D0) (Process.Label.Internal Θ ρ Θ' ρ'))
      .
Proof.
  intros ? ? ? HEPP.
  induction HEPP; intros T τ HWT Θ ρ Θ' ρ' P' Hstep
    T' HT HT';
    inversion HWT; subst; clear HWT;
    try (ProcessProofs.inversion_step; fail).
  * (* e' -> e'0 *)
    ProcessProofs.inversion_step.
    exists (Choreography.Loc B e'0).
    split.
    {
      apply Choreography.LocC with (ThetaA' := Θ');
        ChorEnv.simplify.
    }
    {
      constructor; auto.
    }

  * (* Pairs *)
    ProcessProofs.inversion_step.
    + (* PairC1 *) 
      edestruct IHHEPP1 as [C1' [IH IHl]];
        eauto.
      (* Well-typed weakening of T... *) admit.
      exists (Choreography.Pair C1' C2).
      split; auto.
      apply Choreography.PairC1; auto.
    + (* PairC2 *) 
      edestruct IHHEPP2 as [C2' [IH IHl]];
        eauto.
      (* Well-typed weakening of T... *) admit.
      exists (Choreography.Pair C1 C2').
      split; auto.
      apply Choreography.PairC2; auto.
      {
        admit (* either C1 is a value OR we can use PairDelay rule.
          Need to add a PairDelay rule. *).
      }

  * (* LetIn *)
    ProcessProofs.inversion_step.
    + (* LetInC1 *) 
      edestruct IHHEPP1 as [C1' [IH IHl]];
        eauto.
      admit (* weakening *).
      exists (Choreography.LetIn p C1' C2).
      split; auto.
      apply Choreography.LetInC; auto.
    + (* Lemma: [C1]=Ret v implies let p = C1 in C2 => something *)
      admit.
  * (* delay *)
      edestruct IHHEPP as [C2' [IH IHl]];
        eauto.
      admit.
      exists (Choreography.LetIn p C1 C2').
      split; auto.
      apply Choreography.LetInDelay; auto.
      { admit (*true??*). }
  * inversion Hstep; subst; clear Hstep.
      exists (Choreography.Send D0 e' B').
      split.
      {
        apply Choreography.SendC with (ThetaA' := Θ');
          ChorEnv.simplify.
      }
      {
        constructor; auto.
      }
  * (* SendC *)
      ProcessProofs.inversion_step.
      exists (Choreography.Send D0 e' D0).
      split.
      {
        apply Choreography.SendC with (ThetaA' := Θ');
          ChorEnv.simplify.
      }
      {
        constructor; auto.
      }
    
  * (* SendIf *)
    inversion Hstep; subst; clear Hstep.
    exists (Choreography.If B e'0 C1 C2).
    split.
    {
      apply Choreography.IfC with (ThetaA' := Θ');
        auto;
        try reflexivity.
      { rewrite HT. auto. }
    }
    {
      constructor; auto.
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

    forall D0,
      EPP.Process.EPP D0 C P ->

    exists C' l T ρ T' ρ',
      Choreography.step C T ρ l C' T' ρ' /\
      EPP.Label.EPP D0 T ρ T' ρ' l l0.
       
Proof.
  induction C
    as [p C1 IHC1 C2 IHC2 | A e | | C1  IHC1 C2 IHC2 | A e B | A B | A e tgts C1 C2];
    intros P l0 P' Hstep s HWT D0 HEPP;
    inversion HWT; subst; clear HWT.
  * inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step;
      ProcessProofs.inversion_epsilon.
    + (* [C1]_D = P1, [C2]_D = P2, P1 -l0->P1' *) 
      edestruct IHC1 as [C1' [l [T [ρ [T' [ρ' [IHstep IHl]]]]]]];
        eauto.
      exists (Choreography.LetIn p C1' C2).
      exists l. exists T. exists ρ. exists T'. exists ρ'.
      split; eauto.
      eapply Choreography.LetInC; eauto.
    + (* [C1]_D = Ret v and Val v *) admit (* lemma? *).
    + (* contradiction: [C1]_D0 = Unit but also D0 ∈ C1 *)
      exfalso.
      eapply EPP_unit_inversion in H8; eauto.

    + (* [C1]_D = Pair P0 P3 *)
      assert (Hpair : exists p1 p2, p = Choreography.Pattern.Pair p1 p2).
      {
        rename H8 into HEPP1.
        apply EPP_pair_inversion in HEPP1.
        destruct HEPP1 as [s1' [s2' HWF]].
        (* adjust typing relation *)
        repeat match goal with
        | [ H : Choreography.Pattern.Extends _ _ _ _ _ _ |- _ ] =>
          destruct H
        | [ H : Choreography.WellTyped _ _ _ _ _ |- _ ] =>
          apply Shape.Choreography.well_typed_well_formed in H
        | [ H : Choreography.Pattern.WellTyped _ _ _ _ |- _ ] =>
          apply Shape.Pattern.well_typed_well_formed in H
        end.
        assert (Heq : s1 = Shape.Pair s1' s2').
        { eapply Shape.Choreography.wf_injective; eauto. }
        subst.
        (* p must be a pair *)
        inversion H4; subst; clear H4.
        eexists; eexists; reflexivity.
      }
      destruct Hpair as [p01 [p02 ?]]; subst.
      admit (* I think we need a lemma for this. *).
    + (* D0 ∉ C1 *)
      edestruct IHC2 as [C2' [l [T [ρ [T' [ρ' [IHstep IHl]]]]]]];
        eauto.
      exists (Choreography.LetIn p C1 C2').
      exists l. exists T. exists ρ. exists T'. exists ρ'.
      split; eauto.
      eapply Choreography.LetInDelay; eauto.
      admit (* I expect to be true, but not sure... *).

  * (* Loc *)
    inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step;
      ProcessProofs.inversion_epsilon.
    (* e' -> e'0 *)
    exists (Choreography.Loc A e'0).
    exists (Choreography.Label.Loc A).
    exists (Actor.Map.singleton A T).
    exists cfg.
    exists (Actor.Map.singleton A T').
    exists cfg'.
    split.
    2:{ 
      eapply EPP.Label.EPPLoc; 
      ChorEnv.simplify.
      ChorEnv.solve.
    }
    apply Choreography.LocC with (ThetaA' := T'); 
      auto;
      ChorEnv.simplify.
    ChorEnv.solve.

  * (* Unit*)
    inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step;
      ProcessProofs.inversion_epsilon.
  * (* Pair *) 
    inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step;
      ProcessProofs.inversion_epsilon.
    + edestruct (IHC1 P1)  as [C1' [l [T [ρ [T' [ρ' [IH IHEPP]]]]]]];
        eauto.
      exists (Choreography.Pair C1' C2).
      exists l. exists T. exists ρ. exists T'. exists ρ'.
      split; eauto.
      eapply Choreography.PairC1; eauto.
    + edestruct (IHC2 P2)  as [C2' [l [T [ρ [T' [ρ' [IH IHEPP]]]]]]];
        eauto.
      exists (Choreography.Pair C1 C2').
      exists l. exists T. exists ρ. exists T'. exists ρ'.
      split; eauto.
      eapply Choreography.PairC2; eauto.
      admit (*?? lemma*).

  * (*Send*)
    inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step;
      ProcessProofs.inversion_epsilon.
    + exists (Choreography.Send D0 e' B').
      exists (Choreography.Label.Loc D0).
      exists (Actor.Map.singleton D0 T).
      exists cfg.
      exists (Actor.Map.singleton D0 T').
      exists cfg'.
      split.
      2:{
        constructor; ChorEnv.simplify.
        ChorEnv.solve.
      }
      apply Choreography.SendC with (ThetaA' := T');
        auto;
        ChorEnv.simplify.
      { intros A. ChorEnv.solve. }
    + 
      exists (Choreography.Loc B e).
      exists (Choreography.Label.Send D0 e B).
      exists ChorEnv.empty.
      Print Config.t.
      About Matrix.I.
      set (ρ := {| Config.dim := 0; Config.qstate := Matrix.I 0 |}).
      exists ρ.
      exists ChorEnv.empty.
      exists ρ.
      split.
      2:{ constructor; auto. reflexivity. }
      apply Choreography.SendB; auto. reflexivity.

    + (* How do we know that v (from the step relation) is the same as e (from the choreography)? *)
      exists (Choreography.Loc D0 e).
      exists (Choreography.Label.Send A v D0).
      exists ChorEnv.empty.
      set (ρ := {| Config.dim := 0; Config.qstate := Matrix.I 0 |}).
      exists ρ.
      exists ChorEnv.empty.
      exists ρ.
      split.
      2:{ apply Label.EPPReceive; auto. }
      admit (*???*).
      (*apply Choreography.SendB; auto. reflexivity.*)

    + (* self-send context rule *)
      exists (Choreography.Send D0 e' D0).
      exists (Choreography.Label.Loc D0).
      exists (Actor.Map.singleton D0 T).
      exists cfg.
      exists (Actor.Map.singleton D0 T').
      exists cfg'.
      split; ChorEnv.simplify.
      2:{ apply Label.EPPLoc; ChorEnv.simplify. ChorEnv.solve. }
      apply Choreography.SendC with (ThetaA' := T');
        ChorEnv.simplify.
      ChorEnv.solve. 
  * (* EPR *)
    inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step;
      ProcessProofs.inversion_epsilon.
    + eexists. exists (Choreography.Label.EPR D0 B).
      set (ρ := {| Config.dim := qB; Config.qstate := Matrix.I qB |}).
      eexists. exists ρ. eexists. eexists.
      split.
      {
        econstructor; eauto.
        reflexivity.
        reflexivity.
      }
      {
        econstructor; eauto.
        unfold Label.find_epr_refs. simpl.
        reflexivity.
      }
    + eexists. exists (Choreography.Label.EPR A D0).
      set (ρ := {| Config.dim := qB-1; Config.qstate := Matrix.I (qB-1) |}).
      eexists. exists ρ. eexists. eexists.
      split.
      {
        econstructor; eauto.
        reflexivity.
        reflexivity.
      }
      {
        econstructor; eauto.
        unfold Label.find_epr_refs. simpl.
        f_equal; try reflexivity.
        Lia.lia.
      }
    

  * (* If *)
    inversion HEPP; subst; clear HEPP;
      ProcessProofs.inversion_step;
      ProcessProofs.inversion_epsilon.
    + admit.
    + admit.
    + admit.

Admitted.


Lemma completeness : forall N T ρ l N' T' ρ',
  Network.step N T ρ l N' T' ρ' ->
  forall C τ,
      Choreography.WellTyped ChorEnv.empty ChorEnv.empty T C τ ->
      EPP.Network.EPP_N (Shape.Typ.shape τ) C N ->
  exists C',
    Choreography.step C T ρ l C' T' ρ' 
    /\
    EPP.Network.EPP_N (Shape.Typ.shape τ) C' N'.
Proof.
  intros ? ? ? ? ? ? ? Hstep.
  induction Hstep;
    intros C τ HWF HEPP_N.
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
    assert (Hstep' : exists P0',
        Process.step (Process.epp A C (Shape.Typ.shape τ))
                     (Process.Label.Internal (refs !! A) cfg refsA' cfg')
                     P0'
        /\
        Process.Epsilon P' P0').
        (* Can I use EpsilonStep.t for this? *)
    admit.
    destruct Hstep' as [P0' [Hstep' Heps']].
    (* Claim:
      If [C]_A -internal-> P'
      then exists C',
      C -A-> C' /\ P' =eps=> [C']_A (or equals?)
    *)
    eapply completeness_internal in Hstep'; eauto; try reflexivity.
    2:{ eapply Process.epp_EPP; eauto; try reflexivity.
      eapply Shape.Choreography.well_typed_well_formed; eauto.
    }

    destruct Hstep' as [C' [Hstep' HEPP]].
    
    inversion HEPP; subst; clear HEPP.
    exists C'.
    split; eauto.
    { apply Proofs.EPP_N_spec.
      intros D PD HD.
      rename H1 into HN'.
      rewrite HN' in *.
      Actor.simplify.
      destruct HD as [[? ?] | [? HD]]; subst; try contradiction.
      + (* A = D *)
        admit. (*???*)
      + (* A <> D *)
        (* N[D] = PD *)
        erewrite HEPP_N; eauto.
        eapply Soundness.EpsilonStep.step_epp_epsilon; eauto.
        { eapply Shape.Choreography.well_typed_well_formed; eauto. }
        { simpl. Actor.simplify. }
    } 
    
  * (* send *) admit.
    (* Need special rules for PA and PB; since they are the target of the same C, they should both step to the same C'. *)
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