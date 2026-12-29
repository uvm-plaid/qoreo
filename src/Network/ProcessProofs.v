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
From Qoreo.Network Require Import Shape Process.

(***************************************)
(* lemmas about Congruence/equivalence *)
(***************************************)

  Lemma equal_implies_epsilon' : forall P1 P2,
    Process.Cong.t Process.EqualR P1 P2 ->
    Process.Cong.t Process.EpsilonR P1 P2.
  Proof.
    intros P1 P2 Hcong.
    induction Hcong; try constructor; auto.
    inversion H.
  Qed.

  Lemma equal_implies_epsilon : forall P1 P2,
    Process.Equal P1 P2 ->
    Process.Epsilon P1 P2.
  Proof.
    intros P1 P2 H.
    induction H; try (constructor; auto; fail).
    * eapply Process.Cong.CTrans; eauto.
      apply equal_implies_epsilon'; auto.
  Qed.

(********************)
(* Inversion lemmas *)
(********************)

Lemma equal_ret_inversion : forall e P,
  Process.Equal (Process.Ret e) P ->
  P = Process.Ret e.
Proof.
  intros e P Heq.
  dependent induction Heq; auto.
  inversion H; subst; clear H.
  apply IHHeq; auto.
  inversion H0.
Qed.

Lemma equal_pair_inversion : forall P1 P2 P,
  Process.Equal (Process.Pair P1 P2) P ->
  exists P1' P2',
    P = Process.Pair P1' P2'
    /\ Process.Equal P1 P1'
    /\ Process.Equal P2 P2'.
Proof.
  intros P1 P2 P Heq.
  dependent induction Heq.
  - intros; subst.
    exists P1, P2.
    repeat split; try reflexivity; constructor; reflexivity.
  - inversion H; subst.
    destruct (IHHeq P1' P2' eq_refl)
      as [P1'' [P2'' [HP3 [HE1 HE2]]]].
    exists P1'', P2''; repeat split.
    + exact HP3.
    + eapply Process.Cong.CTrans with (P2 := P1').
      * exact H2.
      * exact HE1.
    + eapply Process.Cong.CTrans with (P2 := P2').
      * exact H4.
      * exact HE2.
    + inversion H0.
Qed.

Lemma equal_let_inversion : forall p P1 P2 P,
  Process.Equal (Process.LetIn p P1 P2) P ->
  exists P1' P2',
    P = Process.LetIn p P1' P2'
    /\ Process.Equal P1 P1'
    /\ Process.Equal P2 P2'.
Proof.
  intros p P1 P2 P Heq.
  dependent induction Heq.
  - intros; subst.
    exists P1, P2.
    repeat split; try reflexivity; constructor; reflexivity.
  - inversion H; subst.
    destruct (IHHeq p2 P1' P2' eq_refl)
      as [P1'' [P2'' [HP3 [HE1 HE2]]]].
    exists P1'', P2''; repeat split.
    + exact HP3.
    + eapply Process.Cong.CTrans with (P2 := P1').
      * exact H5.
      * exact HE1.
    + eapply Process.Cong.CTrans with (P2 := P2').
      * exact H6.
      * exact HE2.
    + inversion H0.
Qed.

Lemma equal_send_inversion : forall e B P,
  Process.Equal (Process.Send e B) P ->
  P = Process.Send e B.
Proof.
  intros e B P Heq.
  dependent induction Heq; auto.
  inversion H; subst; clear H.
  apply IHHeq; auto.
  inversion H0.
Qed.

Lemma equal_receive_inversion : forall B P,
  Process.Equal (Process.Receive B) P ->
  P = Process.Receive B.
Proof.
  intros B P Heq.
  dependent induction Heq; auto.
  inversion H; subst; clear H.
  apply IHHeq; auto.
  inversion H0.
Qed.

Lemma equal_epr_inversion : forall B P,
  Process.Equal (Process.EPR B) P ->
  P = Process.EPR B.
Proof.
  intros B P Heq.
  dependent induction Heq; auto.
  inversion H; subst; clear H.
  apply IHHeq; auto.
  inversion H0.
Qed.

Lemma equal_sendif_inversion : forall e tgt P1 P2 P,
  Process.Equal (Process.SendIf e tgt P1 P2) P ->
  exists tgt' P1' P2',
    P = Process.SendIf e tgt' P1' P2'
    /\ Actor.FSet.Equal tgt' tgt
    /\ Process.Equal P1 P1'
    /\ Process.Equal P2 P2'.
Proof.
  intros e tgt P1 P2 P Heq.
  dependent induction Heq.
  - intros; subst.
    exists tgt, P1, P2.
    split; [reflexivity|].
    split; [intro a; tauto|].
    split; [constructor; reflexivity|constructor; reflexivity].
  - inversion H; subst.
    destruct (IHHeq e2 tgts2 P1' P0' eq_refl)
      as [tgt'' [P1'' [P2'' [HP3 [Htgt [HP1 HP2]]]]]].
    exists tgt'', P1'', P2''; repeat split.
    + exact HP3.
    + intro Hin.
      apply (proj2 (H8 a)).
      apply (proj1 (Htgt a)).
      exact Hin.
    + intro Hin.
      apply (proj2 (Htgt a)).
      apply (proj1 (H8 a)).
      exact Hin.
    + eapply Process.Cong.CTrans with (P2 := P1').
      * exact H6.
      * exact HP1.
    + eapply Process.Cong.CTrans with (P2 := P0').
      * exact H7.
      * exact HP2.
    + inversion H0.
Qed.

Lemma equal_receiveif_inversion : forall B P1 P2 P,
  Process.Equal (Process.ReceiveIf B P1 P2) P ->
  exists P1' P2',
    P = Process.ReceiveIf B P1' P2'
    /\ Process.Equal P1 P1'
    /\ Process.Equal P2 P2'.
Proof.
  intros B P1 P2 P Heq.
  dependent induction Heq.
  - intros; subst.
    exists P1, P2.
    repeat split; try reflexivity; constructor; reflexivity.
  - inversion H; subst.
    destruct (IHHeq B0 P1' P0' eq_refl)
      as [P1'' [P2'' [HP3 [HP1 HP2]]]].
    exists P1'', P2''; repeat split.
    + exact HP3.
    + eapply Process.Cong.CTrans with (P2 := P1').
      * exact H5.
      * exact HP1.
    + eapply Process.Cong.CTrans with (P2 := P0').
      * exact H6.
      * exact HP2.
    + inversion H0.
Qed.


Lemma equal_Unit_inversion : forall P,
  Process.Equal Process.Unit P ->
  P = Process.Unit.
Proof.
  intros P Heq.
  dependent induction Heq; auto; auto.
  apply IHHeq.
  inversion H; subst; clear H; auto.
  inversion H0.
Qed.

Lemma equal_unit_inversion : forall s P,
  Process.Equal (Shape.Process.unit s) P ->
  P = Shape.Process.unit s.
Proof.
  induction s; intros P Heq; simpl in *.
  * dependent induction Heq; auto.
    inversion H; subst; clear H.
    apply IHHeq; auto.
    inversion H0.
  * dependent induction Heq; auto.
    inversion H; subst; clear H.
    apply IHHeq; auto.
    inversion H0.
  * apply equal_pair_inversion in Heq.
    destruct Heq as [P1' [P2' [? [? ?]]]]; subst.
    f_equal.
    apply IHs1; auto.
    apply IHs2; auto.
Qed.

Ltac inversion_eq :=
  repeat match goal with
  | [ H : Process.EqualR _ _ |- _ ] => inversion H
  | [ H : Process.Cong.t _ (_ _) _ |- _ ] => inversion H; subst; clear H
  | [ H : Process.Equal (Process.Ret ?e) ?P |- _ ] =>
    rewrite (equal_ret_inversion e P H) in *;
    clear P H
  | [ H : Process.Equal (Process.Pair ?P1 ?P2) ?P |- _ ] =>
    destruct (equal_pair_inversion P1 P2 P H)
      as [? [? [? [? ?]]]]; subst;
      clear P H
  | [ H : Process.Equal (Process.LetIn ?p ?P1 ?P2) ?P |- _ ] =>
    destruct (equal_let_inversion p P1 P2 P H)
      as [? [? [? [? ?]]]]; subst;
      clear P H
  | [ H : Process.Equal (Process.Send _ _) ?P |- _ ] =>
    rewrite (equal_send_inversion _ _ P H) in *;
    clear P H
  | [ H : Process.Equal (Process.Receive _) ?P |- _ ] =>
    rewrite (equal_receive_inversion _ P H) in *;
    clear P H
  | [ H : Process.Equal (Process.EPR _) ?P |- _ ] =>
    rewrite (equal_epr_inversion _ P H) in *;
    clear P H
  | [ H : Process.Equal (Process.SendIf _ _ _ _) ?P |- _ ] =>
    destruct (equal_sendif_inversion _ _ _ _ P H)
      as [? [? [? [? [? [? ?]]]]]]; subst;
      clear H
  | [ H : Process.Equal (Process.ReceiveIf _ _ _) ?P |- _ ] =>
    destruct (equal_receiveif_inversion _ _ _ P H)
      as [? [? [? [? ?]]]]; subst;
      clear H
  | [ H : Process.Equal Process.Unit ?P |- _ ] =>
    rewrite (equal_Unit_inversion P H) in *;
    clear P H
  | [ H : Process.Equal (Shape.Process.unit _) ?P |- _ ] =>
    rewrite (equal_unit_inversion _ P H) in *;
    clear P H
  end.

Module Confluence.
  Import Process.

  Lemma epsilonR_confluent : forall P P1,
      EpsilonR P P1 ->
      forall P2, EpsilonR P P2 ->
      P1 = P2.
  Proof.
    intros P P1 HP1.
    destruct HP1; intros ? HP2;
      inversion HP2; subst; clear HP2; auto.
  Qed.

  Lemma cong_ret_inversion : forall P e,
    Cong.t EpsilonR (Ret e) P ->
    P = Ret e.
  Proof.
    intros P e H.
    dependent induction H; auto.
    inversion H.
  Qed.
  Lemma epsilon_ret_inversion : forall P e,
    Epsilon (Ret e) P ->
    P = Ret e.
  Proof.
    intros P e H.
    dependent induction H; auto.
    apply cong_ret_inversion in H. subst.
    apply IHClosure. reflexivity.
  Qed.

  Lemma cong_send_inversion : forall P e B,
    Cong.t EpsilonR (Send e B) P ->
    P = Send e B.
  Proof.
    intros P e B H.
    dependent induction H; auto.
    inversion H.
  Qed.

  Lemma cong_receive_inversion : forall P B,
    Cong.t EpsilonR (Receive B) P ->
    P = Receive B.
  Proof.
    intros P B H.
    dependent induction H; auto.
    inversion H.
  Qed.

  Lemma cong_epr_inversion :forall P A,
    Cong.t EpsilonR (Process.EPR A) P ->
    P = EPR A.
  Proof.
    intros P A H.
    dependent induction H; auto.
    inversion H.
  Qed.

  Lemma cong_sendif_inversion : forall b tgts P1 P2 P',
    Cong.t EpsilonR (Process.SendIf b tgts P1 P2) P' ->
    exists P1' P2' tgts',
      P' = Process.SendIf b tgts' P1' P2'
      /\
      Actor.FSet.Equal tgts tgts'
      /\
      Cong.t EpsilonR P1 P1'
      /\
      Cong.t EpsilonR P2 P2'.
  Proof.
    intros.
    dependent induction H.
    * eexists; eexists; eexists; split; try reflexivity.
      split; auto.
    * inversion H. 
  Qed.

  Lemma cong_receiveif_inversion : forall A P1 P2 P',
    Cong.t EpsilonR (Process.ReceiveIf A P1 P2) P' ->
    exists P1' P2',
      P' = Process.ReceiveIf A P1' P2'
      /\
      Cong.t EpsilonR P1 P1'
      /\
      Cong.t EpsilonR P2 P2'.
  Proof.
    intros.
    dependent induction H.
    * eexists; eexists; split; try reflexivity.
      split; auto.
    * inversion H.
  Qed. 

  Lemma cong_letin_inversion : forall p P1 P2 P',
    Cong.t EpsilonR (Process.LetIn p P1 P2) P' ->
    (EpsilonR (Process.LetIn p P1 P2) P')
    \/
    exists P1' P2',
      P' = Process.LetIn p P1' P2'
      /\
      Cong.t EpsilonR P1 P1'
      /\
      Cong.t EpsilonR P2 P2'.
  Proof.
    intros.
    dependent induction H.
    * right. eexists. eexists.
      split; try reflexivity.
      split; auto.
    * inversion H; subst;
      left; constructor.
  Qed.

  Lemma cong_unit_inversion : forall P',
    Cong.t EpsilonR Unit P' ->
    P' = Unit.
  Proof.
    intros.
    dependent induction H; auto.
    inversion H.
  Qed.

  Lemma cong_pair_inversion :  forall P1 P2 P',
    Cong.t EpsilonR (Pair P1 P2) P' ->
    exists P1' P2',
      P' = Pair P1' P2' /\
      Cong.t EpsilonR P1 P1' /\
      Cong.t EpsilonR P2 P2'.
  Proof.
    intros ? ? ? Hcong.
    dependent induction Hcong.
    2:{ inversion H. }
    exists P1'. exists P2'.
    split; auto.
  Qed.

  Lemma cong_LetIn_unit_inversion : forall P P',
    Cong.t EpsilonR (LetIn Expr.Pattern.Unit Unit P) P' ->
    P' = P \/
    (exists P0, P' = LetIn Expr.Pattern.Unit Unit P0
                /\ Cong.t EpsilonR P P0
    ).
  Proof.
    intros.
    dependent induction H.
    * apply cong_unit_inversion in H0; subst.
      right.
      exists P2'. split; auto.
    * inversion H; subst; clear H.
      left; auto.
  Qed.

  Lemma cong_LetIn_pair_inversion : forall p1 p2 P1 P2 P P',
    Cong.t EpsilonR (LetIn (Expr.Pattern.Pair p1 p2) (Pair P1 P2) P) P' ->


    (P' = LetIn p1 P1 (LetIn p2 P2 P))
    \/
    (*
    (exists e1 e2 P0,
      P' = (LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P0)
      /\ P1 = Ret e1
      /\ P2 = Ret e2
      /\ Cong.t EpsilonR P P0
    )
    \/ *)
    (exists P0 P1' P2',
      P' = (LetIn (Expr.Pattern.Pair p1 p2) (Pair P1' P2') P0)
      /\ Cong.t EpsilonR P1 P1'
      /\ Cong.t EpsilonR P2 P2'
      /\ Cong.t EpsilonR P P0
    ).
  Proof.
    intros.
    dependent induction H.
    * inversion H0; subst; clear H0.
      + right.
        do 3 eexists.
        split; [reflexivity | ].
        repeat split; auto.
      + inversion H; subst; clear H.
        (*right. left.
        eexists; eexists; eexists; split; try reflexivity.
        repeat split; auto.*)
    * inversion H; subst; clear H.
      left; auto.
  Qed. 

  Lemma cong_LetIn_ret_pair_inversion : forall p1 p2 e1 e2 P P',
    Cong.t EpsilonR (LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P) P' ->
    (P' = LetIn p1 (Ret e1) (LetIn p2 (Ret e2) P))
    \/
    (exists P0,
      P' = (LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P0)
      /\ Cong.t EpsilonR P P0
    ).
  Proof.
    intros.
    dependent induction H.
    * apply cong_ret_inversion in H0; subst.
      right. eexists. split; [reflexivity | ].
      auto.
    * inversion H; subst; clear H.
      (*left. auto.*)
  Qed.

  Lemma epsilon_send_inversion : forall P e B,
    Epsilon (Send e B) P ->
    P = Send e B.
  Proof.
    intros P e B H.
    dependent induction H; auto.
    apply cong_send_inversion in H. subst.
    apply IHClosure. reflexivity.
  Qed.

  Lemma epsilon_receive_inversion : forall P B,
    Epsilon (Receive B) P ->
    P = Receive B.
  Proof.
    intros P B H.
    dependent induction H; auto.
    apply cong_receive_inversion in H. subst.
    apply IHClosure. reflexivity.
  Qed.

  Lemma epsilon_epr_inversion : forall P A,
    Epsilon (EPR A) P ->
    P = EPR A.
  Proof.
    intros P A H.
    dependent induction H; auto.
    apply cong_epr_inversion in H. subst.
    apply IHClosure. reflexivity.
  Qed.

  Lemma epsilon_unit_inversion : forall P,
    Epsilon Unit P ->
    P = Unit.
  Proof.
    intros P H.
    dependent induction H; auto.
    apply cong_unit_inversion in H. subst.
    apply IHClosure. reflexivity.
  Qed.

  Lemma epsilon_pair_inversion : forall P1 P2 P,
    Epsilon (Pair P1 P2) P ->
    exists P1' P2',
      P = Pair P1' P2' /\ Epsilon P1 P1' /\ Epsilon P2 P2'.
  Proof.
    intros P1 P2 P H.
    dependent induction H.
    - intros; subst.
      exists P1, P2. repeat split; try reflexivity.
    - inversion H; subst.
      + destruct (IHClosure P1' P2' eq_refl)
          as [P1'' [P2'' [HP [H1 H2]]]].
        exists P1'', P2''. repeat split; auto.
        * eapply Cong.CTrans; eauto.
        * eapply Cong.CTrans; eauto.
      + inversion H1.
  Qed.

  Lemma epsilon_sendif_inversion : forall b tgts P1 P2 P,
    Epsilon (SendIf b tgts P1 P2) P ->
    exists P1' P2' tgts',
      P = SendIf b tgts' P1' P2' /\
      Actor.FSet.Equal tgts tgts' /\
      Epsilon P1 P1' /\ Epsilon P2 P2'.
  Proof.
    intros b tgts P1 P2 P H.
    dependent induction H.
    - intros; subst.
      exists P1, P2, tgts. repeat split; try reflexivity; auto.
    - apply cong_sendif_inversion in H.
      destruct H as [Q1 [Q2 [tgts' [HQ [Ht [H1 H2]]]]]].
      subst.
      destruct (IHClosure b tgts' Q1 Q2 eq_refl)
        as [P1' [P2' [tgts'' [HP [Ht' [H1' H2']]]]]].
      exists P1', P2', tgts''. repeat split; auto.
      + specialize (Ht a). specialize (Ht' a). tauto.
      + specialize (Ht a). specialize (Ht' a). tauto.
      + eapply Cong.CTrans; eauto.
      + eapply Cong.CTrans; eauto.
  Qed.

  Lemma epsilon_receiveif_inversion : forall A P1 P2 P,
    Epsilon (ReceiveIf A P1 P2) P ->
    exists P1' P2',
      P = ReceiveIf A P1' P2' /\ Epsilon P1 P1' /\ Epsilon P2 P2'.
  Proof.
    intros A P1 P2 P H.
    dependent induction H.
    - intros; subst.
      exists P1, P2. repeat split; try reflexivity.
    - apply cong_receiveif_inversion in H.
      destruct H as [Q1 [Q2 [HQ [H1 H2]]]]. subst.
      destruct (IHClosure A Q1 Q2 eq_refl)
        as [P1' [P2' [HP [H1' H2']]]].
      exists P1', P2'. repeat split; auto.
      + eapply Cong.CTrans; eauto.
      + eapply Cong.CTrans; eauto.
  Qed.

  Lemma epsilon_letin_inversion : forall p P1 P2 P,
    Epsilon (LetIn p P1 P2) P ->
    exists P1' P2',
      Epsilon P1 P1' /\ Epsilon P2 P2' /\
      (P = LetIn p P1' P2' \/
       exists Q, EpsilonR (LetIn p P1' P2') Q /\ Epsilon Q P).
  Proof.
    intros p P1 P2 P H.
    dependent induction H.
    - intros; subst.
      exists P1, P2. repeat split; try reflexivity. left. reflexivity.
    - apply cong_letin_inversion in H.
      destruct H as [H | [Q1 [Q2 [HQ [H1 H2]]]]].
      + exists P1, P2. repeat split; try reflexivity.
        right. eexists. split; eauto.
      + subst.
        destruct (IHClosure p Q1 Q2 eq_refl)
          as [P1' [P2' [H1' [H2' Hend]]]].
        exists P1', P2'. repeat split; auto.
        * eapply Cong.CTrans; eauto.
        * eapply Cong.CTrans; eauto.
  Qed.

  Lemma epsilon_LetIn_unit_inversion : forall P P',
    Epsilon (LetIn Expr.Pattern.Unit Unit P) P' ->
    exists P0, Epsilon P P0 /\
      (P' = LetIn Expr.Pattern.Unit Unit P0 \/ Epsilon P0 P').
  Proof.
    intros P P' H.
    destruct (epsilon_letin_inversion _ _ _ _ H)
      as [Q1 [Q2 [H1 [H2 [Heq | [Q [Hstep Hrest]]]]]]].
    - apply epsilon_unit_inversion in H1. subst.
      exists Q2. split; auto.
    - apply epsilon_unit_inversion in H1. subst.
      inversion Hstep; subst.
      exists Q. split; auto.
  Qed.

  Lemma epsilon_LetIn_pair_inversion : forall p1 p2 P1 P2 P P',
    Epsilon (LetIn (Expr.Pattern.Pair p1 p2) (Pair P1 P2) P) P' ->
    exists P1' P2' P0,
      Epsilon P1 P1' /\ Epsilon P2 P2' /\ Epsilon P P0 /\
      (P' = LetIn (Expr.Pattern.Pair p1 p2) (Pair P1' P2') P0 \/
       Epsilon (LetIn p1 P1' (LetIn p2 P2' P0)) P').
  Proof.
    intros p1 p2 P1 P2 P P' H.
    destruct (epsilon_letin_inversion _ _ _ _ H)
      as [Q1 [Q2 [H1 [H2 Hend]]]].
    destruct (epsilon_pair_inversion _ _ _ H1)
      as [P1' [P2' [Heq [HP1 HP2]]]].
    subst Q1.
    exists P1', P2', Q2. repeat split; auto.
    destruct Hend as [Heq | [Q [Hstep Hrest]]].
    - left. exact Heq.
    - right. inversion Hstep; subst. exact Hrest.
  Qed.

  Lemma epsilon_LetIn_ret_pair_inversion : forall p1 p2 e1 e2 P P',
    Epsilon
      (LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P) P' ->
    exists P0,
      P' = LetIn (Expr.Pattern.Pair p1 p2) (Ret (Expr.Pair e1 e2)) P0 /\
      Epsilon P P0.
  Proof.
    intros p1 p2 e1 e2 P P' H.
    destruct (epsilon_letin_inversion _ _ _ _ H)
      as [Q1 [Q2 [H1 [H2 [Heq | [Q [Hstep Hrest]]]]]]].
    - apply epsilon_ret_inversion in H1. subst.
      exists Q2. auto.
    - apply epsilon_ret_inversion in H1. subst.
      inversion Hstep.
  Qed.

  Lemma epsilon_shape_unit_inversion : forall s P,
    Epsilon (Shape.Process.unit s) P ->
    P = Shape.Process.unit s.
  Proof.
    induction s; intros P H; simpl in *.
    - apply epsilon_unit_inversion; exact H.
    - apply epsilon_unit_inversion; exact H.
    - destruct (epsilon_pair_inversion _ _ _ H)
        as [P1 [P2 [Heq [H1 H2]]]].
      subst. f_equal; auto.
  Qed.

  Lemma cong_epsilon_confluent : forall P P1 P2,
      Cong.t EpsilonR P P1 ->
      Cong.t EpsilonR P P2 ->

      exists P0, Cong.t EpsilonR P1 P0 /\ Cong.t EpsilonR P2 P0.
  Proof.
    induction P; intros P01 P02 H1 H2.
    * inversion H1; subst; clear H1.
      2:{
        inversion H; subst; clear H.
        +
          apply cong_LetIn_unit_inversion in H2.
          destruct H2 as [? | [P0 [? H0]]]; subst; auto.
          { eexists; split; reflexivity. }
          exists P0.
          split; auto.
          { constructor; auto. constructor. }
        + apply cong_LetIn_pair_inversion in H2.
          destruct H2 as [? |  H2].
          - subst. eexists; split; reflexivity.
          (*- destruct H2 as [? [? [? [? [? [? H2]]]]]];
              subst.
            exists (LetIn p1 (Ret x) (LetIn p2 (Ret x0) x1)).
            split.
            { constructor; try reflexivity.
              constructor; try reflexivity.
              auto.
            }
            {
              apply Cong.BaseCong.
              apply LetPairRet.
            }*)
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
              constructor; auto.
              constructor; auto.
            }
            {
              apply Cong.BaseCong.
              constructor.
            }
(*
        + apply cong_LetIn_ret_pair_inversion in H2.
          destruct H2 as [? | [P02' [? H2]]];
            subst.
          { eexists; split; reflexivity. }
          exists (LetIn p1 (Ret e1) (LetIn p2 (Ret e2) P02')).
          split.
          {
            constructor; auto; try reflexivity.
            constructor; auto; try reflexivity.
          }
          {
            apply Cong.BaseCong.
            constructor.
          }
            *)
      }

      inversion H2; subst; clear H2.
      2:{
        inversion H; subst; clear H.
        + apply cong_unit_inversion in H6; subst.
          exists P2'. split; [ | auto ].
          { repeat constructor. }
        + inversion H6; subst; clear H6.
          { 
            exists (LetIn p1 P1'0 (LetIn p0 P2'0 P2')).
            split.
            { apply Cong.BaseCong. constructor. }
            { constructor; auto. constructor; auto. }
          }
          {
            inversion H; subst; clear H.
            (*exists (LetIn p1 (Ret e1) (LetIn p0 (Ret e2) P2')).
            split.
            { apply Cong.BaseCong. constructor. }
            { constructor; auto; try reflexivity.
              constructor; auto; try reflexivity.
            }*)
          }

        (*
        + apply cong_ret_inversion in H6; subst.
          exists (LetIn p1 (Ret e1) (LetIn p0 (Ret e2) P2')).
            split.
            { apply Cong.BaseCong. constructor. }
            { constructor; auto; try reflexivity.
              constructor; auto; try reflexivity.
            }
              *)

      }

      destruct (IHP1 P1' P1'0) as [P01 [HP01 HP01']];
        subst; auto;
      destruct (IHP2 P2' P2'0) as [P02 [HP02 HP02']];
        subst; auto.
      + 
        exists (LetIn p0 P01 P02).
        split.
        { constructor; auto. }
        { constructor; auto. }
    * apply cong_ret_inversion in H1; subst.
      apply cong_ret_inversion in H2; subst.
      eexists; split; reflexivity.
    * apply cong_unit_inversion in H1; subst.
      apply cong_unit_inversion in H2; subst.
      eexists; split; reflexivity. 
    * inversion H1; subst; clear H1.
      2:{
        inversion H; subst; clear H.
        (*inversion H2; subst; clear H2.
        2:{ inversion H; subst. eexists; split; reflexivity. }
        apply cong_ret_inversion in H1; subst.  
        apply cong_ret_inversion in H4; subst.
        exists (Ret (Expr.Pair e1 e2)).
        split; try reflexivity.
        { constructor. constructor. }
         *)
      }
      inversion H2; subst; clear H2.
      2:{
        inversion H; subst; clear H.
        (*apply cong_ret_inversion in H3; subst.  
        apply cong_ret_inversion in H5; subst.
        exists (Ret (Expr.Pair e1 e2)).
        split; try reflexivity.
        { constructor. constructor. }
         *)
      }
      destruct (IHP1 P1' P1'0) as [P01 [HP01 HP01']]; auto.
      destruct (IHP2 P2' P2'0) as [P02 [HP02 HP02']]; auto.
      exists (Pair P01 P02).
      split; constructor; auto.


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
      exists (SendIf t t0 P01 P02).
      split.
      + constructor; auto.
        intro a. specialize (Htgts a). tauto.
      + constructor; auto.
        intro a. specialize (Htgts' a). tauto.

    * apply cong_receiveif_inversion in H1; subst.
      destruct H1 as [P1' [P2' [? [HP1' HP2']]]].
      subst.
      apply cong_receiveif_inversion in H2; subst.
      destruct H2 as [P1'' [P2'' [? [HP1'' HP2'']]]].
      subst.
      destruct (IHP1 P1' P1'') as [P01 [HP01 HP01']]; auto.
      destruct (IHP2 P2' P2'') as [P02 [HP02 HP02']]; auto.
      exists (ReceiveIf t P01 P02).
      split; constructor; auto.
  Qed.

  Lemma epsilon_confluent' : forall P P1,
      Epsilon P P1 ->
      forall P2, Cong.t EpsilonR P P2 ->

      exists P0,
        Cong.t EpsilonR P1 P0 /\
        Epsilon P2 P0.
  Proof.
    intros P P1 H1.
    induction H1; intros P02 H2; subst.
    * exists P02; split; auto. reflexivity.
    * (* P1 -> P2 => P3   -> P03
         |        \       /^
         |         P02'
         |        /        
         P1 -> P02
    *)
      destruct (cong_epsilon_confluent P1 P2 P02)
        as [P02' [H02 H02']]; auto.
      destruct (IHClosure P02') as [P03 [H03 H03']]; auto.
      exists P03.
      split; auto.
      apply Cong.CTrans with (P2 := P02'); auto.
  Qed.

  Lemma epsilon_confluent : forall P P1 P2,
      Epsilon P P1 ->
      Epsilon P P2 ->

      exists P0,
        Epsilon P1 P0 /\
        Epsilon P2 P0.
  Proof.
    intros P P1 P2 H.
    revert P2.
    induction H; intros P02 H2; subst.
    * exists P02; split; auto. reflexivity.
    *
      (*
          P1 -> P2 => P3
          ||    ||      \\
          ||     P01   == P03
          ||    |
          P1 => P02
      *)
      edestruct (epsilon_confluent' P1 P02)
        as [P01 [H01 H01']];
        eauto.
      destruct (IHClosure P01)
        as [P03 [H03 H03']];
        auto.
      exists P03. split; auto.
      rewrite <- H03'.
      apply Cong.CBase; auto.
  Qed.

End Confluence.


Ltac inversion_epsilon :=
  repeat match goal with
  | [ H : Process.EpsilonR Process.Unit _ |- _ ] => inversion H
  | [ H : Process.EpsilonR _ Process.Unit |- _ ] =>
    inversion H; subst; clear H
  (*
  | [ H : Process.EpsilonR (Process.Ret _) _ |- _ ] => inversion H
  | [ H : Process.EpsilonR _ (Process.Ret _) |- _ ] =>
    inversion H; subst; clear H
  | [ H : Process.EpsilonR (Process.Pair _ _) _ |- _ ] =>
    inversion H; subst; clear H
  | [ H : Process.EpsilonR (Process.Send _ _) _ |- _ ] =>
    inversion H; subst; clear H
  | [ H : Process.EpsilonR (Process.Receive _) _ |- _ ] =>
    inversion H; subst; clear H
  | [ H : Process.EpsilonR (Process.EPR _) _ |- _ ] =>
    inversion H; subst; clear H
  *)
  | [ H : Process.EpsilonR (_ _) _ |- _ ] =>
    inversion H; subst; clear H
  | [ H : Process.EpsilonR _ (_ _) |- _ ] =>
    inversion H; subst; clear H

  | [ H : Process.Cong.t Process.EpsilonR (_ _) _ |- _ ] =>
    inversion H; subst; clear H
  | [ H : Process.Epsilon (Process.Ret ?e) ?P |- _ ] =>
    apply Confluence.epsilon_ret_inversion in H; subst
  | [ H : Process.Epsilon (Process.Pair ?P1 ?P2) ?P |- _ ] =>
    destruct (Confluence.epsilon_pair_inversion P1 P2 P H)
      as [? [? [? [? ?]]]]; clear H; subst
  | [ H : Process.Epsilon
        (Process.LetIn Expr.Pattern.Unit Process.Unit ?P0) ?P |- _ ] =>
    destruct (Confluence.epsilon_LetIn_unit_inversion P0 P H)
      as [? [? [? | ?]]]; clear H; subst
  | [ H : Process.Epsilon
        (Process.LetIn (Expr.Pattern.Pair ?p1 ?p2)
          (Process.Pair ?P1 ?P2) ?P0) ?P |- _ ] =>
    destruct (Confluence.epsilon_LetIn_pair_inversion p1 p2 P1 P2 P0 P H)
      as [? [? [? [? [? [? [? | ?]]]]]]]; clear H; subst
  | [ H : Process.Epsilon
        (Process.LetIn (Expr.Pattern.Pair ?p1 ?p2)
          (Process.Ret (Expr.Pair ?e1 ?e2)) ?P0) ?P |- _ ] =>
    destruct (Confluence.epsilon_LetIn_ret_pair_inversion p1 p2 e1 e2 P0 P H)
      as [? [? ?]]; clear H; subst
  | [ H : Process.Epsilon (Process.LetIn ?p ?P1 ?P2) ?P |- _ ] =>
    destruct (Confluence.epsilon_letin_inversion p P1 P2 P H)
      as [? [? [? [? [? | [? [? ?]]]]]]]; clear H; subst
  | [ H : Process.Epsilon (Process.Send _ _) _ |- _ ] =>
    apply Confluence.epsilon_send_inversion in H; subst
  | [ H : Process.Epsilon (Process.Receive _) _ |- _ ] =>
    apply Confluence.epsilon_receive_inversion in H; subst
  | [ H : Process.Epsilon (Process.EPR _) _ |- _ ] =>
    apply Confluence.epsilon_epr_inversion in H; subst
  | [ H : Process.Epsilon (Process.SendIf ?e ?tgts ?P1 ?P2) ?P |- _ ] =>
    destruct (Confluence.epsilon_sendif_inversion e tgts P1 P2 P H)
      as [? [? [? [? [? [? ?]]]]]]; clear H; subst
  | [ H : Process.Epsilon (Process.ReceiveIf ?A ?P1 ?P2) ?P |- _ ] =>
    destruct (Confluence.epsilon_receiveif_inversion A P1 P2 P H)
      as [? [? [? [? ?]]]]; clear H; subst
  | [ H : Process.Epsilon Process.Unit _ |- _ ] =>
    apply Confluence.epsilon_unit_inversion in H; subst
  | [ H : Process.Epsilon (Shape.Process.unit _) _ |- _ ] =>
    apply Confluence.epsilon_shape_unit_inversion in H; subst
  end.



(**************************************)
(* Proofs about operational semantics *)
(**************************************)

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


Lemma unit_expr_step_contradiction : forall s e T cfg e' T' cfg',
  Process.Ret e = Shape.Process.unit s ->
  ~ Expr.step e T cfg e' T' cfg'.
Proof.
  intros s e T cfg e' T' cfg' Heq _.
  induction s; simpl in Heq; inversion Heq.
Qed.


Lemma unit_step_contradiction : forall s l P,
  Process.step (Shape.Process.unit s) l P ->
  P = Shape.Process.unit s /\ l = Label.Epsilon.
Proof.
  induction s; intros l P Hstep; simpl in Hstep.
  * inversion Hstep; subst; clear Hstep.
    split; auto.
    apply Confluence.cong_unit_inversion in H.
    auto.
  * inversion Hstep; subst; clear Hstep.
    split; auto.
    apply Confluence.cong_unit_inversion in H.
    auto.
  * inversion Hstep; subst; clear Hstep.
    + apply Confluence.cong_pair_inversion in H.
      destruct H as [P1' [P2' [? [? ?]]]]; subst; auto.
      simpl.
      erewrite <- Confluence.epsilon_shape_unit_inversion.
      2:{ apply Cong.CBase; eauto. }
      erewrite <- Confluence.epsilon_shape_unit_inversion.
      2:{ apply Cong.CBase; eauto. }
      split; auto.
    + simpl.
      inversion_eq. f_equal.
      edestruct IHs1; eauto; subst; auto.
    + simpl.
      inversion_eq. f_equal.
      edestruct IHs2; eauto; subst; auto.
Qed.


Ltac inversion_step :=
  repeat match goal with
  | [ H : Process.step Process.Unit _ _ |- _ ] =>
    inversion H; subst; clear H
  | [ H : Process.step (Process.Ret _) _ _ |- _ ] =>
    inversion H; subst; clear H
  | [ H : Expr.step Expr.Unit _ _ _ _ _ |- _ ] =>
    inversion H
  | [ H : Process.step (Shape.Process.unit _) _ _ |- _ ] =>
    apply unit_step_contradiction in H;
    destruct H as [? ?]; subst
  | [ H : Process.Ret ?e = Shape.Process.unit ?s,
      Hstep : Expr.step ?e _ _ _ _ _ |- _ ] =>
      apply (unit_expr_step_contradiction s e _ _ _ _ _ H) in Hstep;
      contradiction
  | [ H : Process.step (_ _) _ _ |- _ ] => 
    inversion H; subst; clear H
  end.