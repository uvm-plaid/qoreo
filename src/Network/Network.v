(**
*)



From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Import Process.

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


    Definition t := Actor.Map.t (Process.t).


  Definition Epsilon N N' := forall A P P',
    Actor.Map.MapsTo A P N ->
    Actor.Map.MapsTo A P' N' ->
    Network.Process.Epsilon P P'.

  #[global] Instance EpsilonProper :
    Proper (Actor.Map.Equal ==> Actor.Map.Equal ==> iff) Epsilon.
  Admitted.

  #[global] Instance EpsilonRefl : Reflexive Epsilon.
  Admitted.

  #[global] Instance EpsilonTrans : Transitive Epsilon.
  Admitted.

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

    | Eps : forall N refs cfg N' refs' cfg',
      Epsilon N N' ->
      ChorEnv.Equal refs' refs ->
      cfg' = cfg ->
      step N refs cfg Choreography.Label.Epsilon N' refs' cfg'

    | Send : forall PA PA' PB PB' N refs refs' cfg cfg' (A B : Actor.t) v N',

      (*TODO: add A <> B ->*)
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
