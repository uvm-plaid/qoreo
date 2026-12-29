From Qoreo.Base Require Actor.
From Qoreo.Expr Require Expr.
From Qoreo.Network Require Import Process ProcessProofs Shape.

Example inversion_epsilon_ret e P :
  Process.Epsilon (Process.Ret e) P -> P = Process.Ret e.
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example inversion_epsilon_atomic e A P :
  Process.Epsilon (Process.Send e A) P -> P = Process.Send e A.
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example inversion_epsilon_receive A P :
  Process.Epsilon (Process.Receive A) P -> P = Process.Receive A.
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example inversion_epsilon_epr A P :
  Process.Epsilon (Process.EPR A) P -> P = Process.EPR A.
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example inversion_epsilon_unit P :
  Process.Epsilon Process.Unit P -> P = Process.Unit.
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example inversion_epsilon_pair P1 P2 P :
  Process.Epsilon (Process.Pair P1 P2) P ->
  exists P1' P2',
    P = Process.Pair P1' P2' /\
    Process.Epsilon P1 P1' /\ Process.Epsilon P2 P2'.
Proof.
  intro H. inversion_epsilon. eauto.
Qed.

Example inversion_epsilon_sendif e tgts P1 P2 P :
  Process.Epsilon (Process.SendIf e tgts P1 P2) P ->
  exists P1' P2' tgts',
    P = Process.SendIf e tgts' P1' P2' /\
    Actor.FSet.Equal tgts tgts' /\
    Process.Epsilon P1 P1' /\ Process.Epsilon P2 P2'.
Proof.
  intro H. inversion_epsilon.
  eexists; eexists; eexists. split; [reflexivity |]. split; eauto.
Qed.

Example inversion_epsilon_receiveif A P1 P2 P :
  Process.Epsilon (Process.ReceiveIf A P1 P2) P ->
  exists P1' P2',
    P = Process.ReceiveIf A P1' P2' /\
    Process.Epsilon P1 P1' /\ Process.Epsilon P2 P2'.
Proof.
  intro H. inversion_epsilon. eauto.
Qed.

Example inversion_epsilon_letin p P1 P2 P :
  Process.Epsilon (Process.LetIn p P1 P2) P ->
  exists P1' P2',
    Process.Epsilon P1 P1' /\ Process.Epsilon P2 P2' /\
    (P = Process.LetIn p P1' P2' \/
     exists Q, Process.EpsilonR (Process.LetIn p P1' P2') Q /\
               Process.Epsilon Q P).
Proof.
  intro H. inversion_epsilon.
  all: eexists; eexists; split; [eassumption |]; split; [eassumption |].
  - left. reflexivity.
  - right. eexists. eauto.
Qed.

Example inversion_epsilon_let_unit P P' :
  Process.Epsilon (Process.LetIn Expr.Pattern.Unit Process.Unit P) P' ->
  exists P0, Process.Epsilon P P0 /\
    (P' = Process.LetIn Expr.Pattern.Unit Process.Unit P0 \/
     Process.Epsilon P0 P').
Proof.
  intro H. inversion_epsilon.
  all: eexists; split; [eassumption |].
  - left. reflexivity.
  - right. assumption.
Qed.

Example inversion_epsilon_let_pair p1 p2 P1 P2 P P' :
  Process.Epsilon
    (Process.LetIn (Expr.Pattern.Pair p1 p2) (Process.Pair P1 P2) P) P' ->
  exists P1' P2' P0,
    Process.Epsilon P1 P1' /\ Process.Epsilon P2 P2' /\
    Process.Epsilon P P0.
Proof.
  intro H. inversion_epsilon.
  all: eexists; eexists; eexists;
    split; [eassumption |]; split; eassumption.
Qed.

Example inversion_epsilon_let_ret_pair p1 p2 e1 e2 P P' :
  Process.Epsilon
    (Process.LetIn (Expr.Pattern.Pair p1 p2)
      (Process.Ret (Expr.Pair e1 e2)) P) P' ->
  exists P0,
    P' = Process.LetIn (Expr.Pattern.Pair p1 p2)
           (Process.Ret (Expr.Pair e1 e2)) P0 /\
    Process.Epsilon P P0.
Proof.
  intro H. inversion_epsilon. eauto.
Qed.

Example inversion_epsilon_root_target P :
  Process.EpsilonR P Process.Unit ->
  P = Process.LetIn Expr.Pattern.Unit Process.Unit Process.Unit.
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example inversion_epsilon_root_ret_target P e :
  Process.EpsilonR P (Process.Ret e) ->
  P = Process.LetIn Expr.Pattern.Unit Process.Unit (Process.Ret e).
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example inversion_epsilon_shape_unit s P :
  Process.Epsilon (Shape.Process.unit s) P -> P = Shape.Process.unit s.
Proof.
  intro H. inversion_epsilon. reflexivity.
Qed.

Example epsilon_let_unit_two_steps e :
  Process.Epsilon
    (Process.LetIn Expr.Pattern.Unit Process.Unit
      (Process.LetIn Expr.Pattern.Unit Process.Unit (Process.Ret e)))
    (Process.Ret e).
Proof.
  eapply Process.Cong.CTrans.
  - apply Process.Cong.BaseCong. constructor.
  - eapply Process.Cong.CTrans.
    + apply Process.Cong.BaseCong. constructor.
    + reflexivity.
Qed.

Example epsilon_let_pair_reduces_twice e :
  Process.Epsilon
    (Process.LetIn (Expr.Pattern.Pair Expr.Pattern.Unit Expr.Pattern.Unit)
      (Process.Pair Process.Unit Process.Unit) (Process.Ret e))
    (Process.Ret e).
Proof.
  eapply Process.Cong.CTrans.
  - apply Process.Cong.BaseCong. constructor.
  - eapply Process.Cong.CTrans.
    + apply Process.Cong.BaseCong. constructor.
    + eapply Process.Cong.CTrans.
      * apply Process.Cong.BaseCong. constructor.
      * reflexivity.
Qed.
