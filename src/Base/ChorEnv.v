From QuantumLib Require Import Matrix Pad Quantum.
From Stdlib Require Import FSets.FSetFacts.
From Stdlib Require Import FSets.FMapFacts.
From Stdlib Require Import FSets.FSetProperties.
From Stdlib Require Import String Morphisms (* for Proper *).
Require Import Setoid. (* for setoid_replace with *)
From Qoreo.Base Require Var Actor Config.

(* FLAG: are these imported some other way? *)
Module VFacts := FSetFacts.Facts Var.FSet.
Module AFacts := FSetFacts.Facts Actor.FSet.
Module VMFacts := FMapFacts.Facts Var.Map.
Module AMFacts := FMapFacts.Facts Actor.Map.
Module VProps := FSetProperties.Properties Var.FSet.

    Definition t T := Actor.Map.t (Var.Map.t T).
    
    Definition find {T} (A : Actor.t) (G : t T) : Var.Map.t T :=
        match Actor.Map.find A G with
        | Some D => D
        | None => Var.Map.empty _
        end.


    Definition empty {T} : ChorEnv.t T := Actor.Map.empty _.

    (* equivalence of ChorEnv.t *)
    Definition Equal {T} (G1 G2 : t T) : Prop := 
    (*Actor.Map.Equiv (Var.Map.Equal) G1 G2.*)
      forall A, Var.Map.Equal (find A G1) (find A G2).

    Definition Empty {T} (G : t T) : Prop :=
      forall A, Var.Map.Equal (find A G) (Var.Map.empty _).

    Definition Disjoint {T} (CE1 CE2 : t T) : Prop :=
      forall A, Var.Map.Properties.Disjoint (find A CE1) (find A CE2).

    Definition add {T} (A : Actor.t) (x : Var.t) (tau : T) (G : t T) : t T :=
        let D := find A G in
        Actor.Map.add A (Var.Map.add x tau D) G.

    Definition remove {T} (A : Actor.t) (x : Var.t) (CE : t T) :  t T :=
      (Actor.Map.add A (Var.Map.remove x (find A CE)) CE).

    Definition dominus {T} (CE1 CE2 : t T) :  t T :=
      Actor.FSet.fold
        (fun A acc =>
          Actor.Map.add A (Var.Map.setminus (Var.Map.domain (find A CE2)) (find A CE1)) acc)
        (Actor.Map.domain CE1) ChorEnv.empty.

    Definition MapsTo {T} (A : Actor.t) (x : Var.t) (tau : T) (G : t T) : Prop :=
      Var.Map.MapsTo x tau (find A G).


  Module Notation.
    Declare Scope qoreo_scope.
    #[global] Notation "T '!!' A" := (ChorEnv.find A T)
      (at level 20, A at next level)
  : qoreo_scope.
    (*Import Notation.*)
    Open Scope qoreo_scope.
    Delimit Scope qoreo_scope with qoreo.
  End Notation.
  Import Notation.

    Definition concat {T} (CE1 CE2 : t T) : t T :=
      let dom := Actor.FSet.union (Actor.Map.domain CE1) (Actor.Map.domain CE2) in
      Actor.FSet.fold
        (fun A acc =>
          Actor.Map.add A (Var.Map.concat (CE1!!A) (CE2!!A)) acc)
        dom ChorEnv.empty.

    Definition disjoint {T} (CE1 CE2 : t T) : bool :=
      Actor.FSet.for_all
        (fun A =>
          Var.FSet.is_empty
            (Var.FSet.inter
              (Var.Map.domain (CE1!!A))
              (Var.Map.domain (CE2!!A)))) 
        (Actor.Map.domain CE1).
      

    Definition Partition {T} (M1 M2 M3 : ChorEnv.t T) :=
      forall A, Var.Map.Partition (ChorEnv.find A M1) (ChorEnv.find A M2) (ChorEnv.find A M3).
    Import List.ListNotations.
    Inductive PartitionList {α} : ChorEnv.t α -> list (ChorEnv.t α) -> Prop :=
    | PartitionEq : forall M, PartitionList M [M]
    | PartitionCons : forall M M1 M2 ls,
      Partition M M1 M2 ->
      PartitionList M2 ls ->
      PartitionList M (M1::ls).

    Definition EmptyExcept {α} As (M : ChorEnv.t α) :=
      forall A, ~ Actor.FSet.In A As ->
      Var.Map.Empty (ChorEnv.find A M).


    Definition WellScoped (T : ChorEnv.t nat) (cfg : Config.t) : Prop :=
      forall A, Config.WellScoped (ChorEnv.find A T) cfg.

    
    Definition epr (A B : Actor.t) (refs : t nat) (cfg : Config.t)
                  : Var.t * Var.t * t nat * Config.t :=
      match Config.epr_cfg cfg with
      | (idx1, idx2, cfg') =>
        let x1 := (* Var.fresh (find A refs) in*) idx1 in
        let refs' := add A x1 idx1 refs in
        let x2 := (*Var.fresh (find B refs') in*) idx2 in
        let refs'' := add B x2 idx2 refs' in

        (x1, x2, refs'', cfg')
      end.

    Ltac simplify := 
      repeat match goal with
      | [ H : PartitionList _ _ |- _ ] => inversion H; subst; clear H
      end;
      repeat (Actor.simplify; Var.simplify).


    (** properties of find *)

    Lemma find_add : forall T A B x (a : T) G,
      (ChorEnv.find A (ChorEnv.add B x a G))
      = (if Actor.eq_dec A B then Var.Map.add x a (ChorEnv.find A G) else ChorEnv.find A G).
    Proof.
      intros.
      unfold ChorEnv.add, ChorEnv.find.
      autorewrite with actor_db.
      repeat Actor.Map.Tactics.reduce_eq_dec.
      + destruct (Actor.Map.find B G); try reflexivity.
      + destruct (Actor.Map.find B G); try reflexivity.
    Qed.
    #[global] Hint Rewrite find_add : var_db.


    Lemma find_add' : forall {T} A B M (M' : t T),
      (find A (Actor.Map.add B M M'))
      = (if Actor.eq_dec A B then M else find A M').
    Proof.
      intros.
      unfold find.
      Actor.simplify.
    Qed.
    #[global] Hint Rewrite @find_add' : var_db.

    Lemma find_remove : forall {T} A B x (G : t T),
      (find A (ChorEnv.remove B x G))
      = (if Actor.eq_dec A B then Var.Map.remove x (find B G) else find A G).
    Proof.
      intros.
      unfold find. unfold remove.
      autorewrite with actor_db.
      repeat Actor.Map.Tactics.reduce_eq_dec; try reflexivity.
    Qed.
    #[global] Hint Rewrite @find_remove : var_db.

    Lemma find_remove' : forall T A B (G : t T),
      (find A (Actor.Map.remove B G))
      = if Actor.eq_dec A B then Var.Map.empty _ else find A G.
    Proof.
      intros T A B G.
      unfold find. Actor.simplify.
    Qed.
    #[global] Hint Rewrite find_remove' : var_db.

    Global Instance findProper : forall T, Proper (eq ==> Equal ==> Var.Map.Equal) (@find T).
    Proof.
      intros T ? A ? env1 env2 Henv; subst.
      unfold Equal in Henv.
      apply Henv.
    Qed.

    Global Instance DisjointProper : forall T, Proper (Equal ==> Equal ==> iff) (@Disjoint T).
    Proof.
      intros T CE1 CE1' ? CE2 CE2' ?; subst.
      split; intros.
      unfold Disjoint; intros.
      unfold Disjoint in H1.
      specialize (H1 A).
      rewrite <- H.
      rewrite <- H0.
      auto.
      unfold Disjoint; intros.
      unfold Disjoint in H1.
      specialize (H1 A).
      rewrite H.
      rewrite H0.
      auto.
    Qed.

    Lemma in_domain' : forall {T} A (CE : t T),
        ~ Actor.Map.find A CE = None -> Actor.FSet.In A (Actor.Map.domain CE).
    Proof.
      intros.
      destruct (Actor.Map.Proofs.domain_In (Var.Map.t T) A CE) as [ _ HdomIn ].
      destruct (AMFacts.in_find_iff (elt:=Var.Map.t T) CE A) as [ _ Hinfind ].
      specialize (Hinfind H).
      specialize (HdomIn Hinfind).
      auto.
    Qed.
      
    Lemma in_domain :  forall {T} A k (CE : t T),
        Var.Map.S.In k (Var.Map.domain (CE !! A)) -> Actor.FSet.In A (Actor.Map.domain CE).
    Proof.
      intros.
      unfold ChorEnv.find in H.
      assert (~ Actor.Map.find A CE = None).
      {
        intros Hcontra.
        simpl in H.
        destruct (Var.Map.Proofs.domain_In T k
                      (match Actor.Map.find (elt:=Var.Map.t T) A CE with
                       | Some D => D
                       | None => Var.Map.empty T
                       end)) as [ Hdomin _ ].
        specialize (Hdomin H).
        destruct (Actor.Map.find (elt:=Var.Map.t T) A CE).
        discriminate.
        destruct (VMFacts.empty_in_iff T k) as [ Hcontra2 _ ].
        apply Hcontra2; auto.
      }
      apply in_domain'; auto.
    Qed.

    Lemma empty_inter : forall s1 s2,
        Var.FSet.is_empty (Var.FSet.inter s1 s2) = true ->
        forall k, ~ Var.FSet.In k s1 \/  ~ Var.FSet.In k s2.
    Proof.
      intros s1 s2 Hempty k.
      pose proof (Var.FSet.is_empty_2 Hempty).
      assert (~ (Var.FSet.In k s1 /\ Var.FSet.In k s2) -> (~ Var.FSet.In k s1 \/ ~ Var.FSet.In k s2)).
      tauto.
      apply H0.
      intros Hcontra.
      destruct (VFacts.inter_iff s1 s2 k).
      specialize (H2 Hcontra).
      pose proof (VProps.empty_is_empty_1).
      specialize (H3 (Var.FSet.inter s1 s2) H).
      rewrite H3 in H2.
      apply (VFacts.empty_iff k); auto.
    Qed.
      
    Lemma disjoint_1 : forall {T} (CE1 CE2 : t T),
        disjoint CE1 CE2 = true -> Disjoint CE1 CE2.
    Proof.
      intros.
      unfold Disjoint.
      unfold Var.Map.Properties.Disjoint; intros.
      unfold disjoint in H.
      intros Hcontra.
      pose proof Actor.FSet.for_all_2 as Hforall.
      specialize (Hforall (Actor.Map.domain CE1)
                    (fun A : Actor.FSet.elt =>
                       Var.FSet.is_empty
                         (Var.FSet.inter
                            (Var.Map.domain (CE1 !! A)) (Var.Map.domain (CE2 !! A))))).
      assert
        (SetoidList.compat_bool eq
           (fun A : Actor.FSet.elt =>
              Var.FSet.is_empty
                (Var.FSet.inter (Var.Map.domain (CE1 !! A)) (Var.Map.domain (CE2 !! A))))) as Hcompat.
      congruence.
      specialize (Hforall Hcompat H A).
      destruct (Var.Map.Proofs.domain_In T k (CE1 !! A)) as [ _ HdominCE1].
      destruct Hcontra as [HcontraCE1 HcontraCE2].
      specialize (HdominCE1 HcontraCE1).
      specialize (Hforall (in_domain A k CE1 HdominCE1)).
      cbv beta in Hforall.
      destruct (empty_inter (Var.Map.domain (CE1 !! A)) (Var.Map.domain (CE2 !! A)) Hforall k).
      contradiction.
      destruct (Var.Map.Proofs.domain_In T k (CE2 !! A)) as [ _ HdominCE2 ].
      specialize (HdominCE2 HcontraCE2).
      contradiction.
    Qed.
    
    Lemma find_concat : forall A T (M1 M2 : t T),
      find A (Actor.Map.concat M1 M2) =
        match Actor.Map.find A M1 with
        | Some D1 => D1
        | None => find A M2
        end.
    Proof.
      intros. unfold find.
      Actor.simplify.
      destruct (Actor.Map.find A M1); auto.
    Qed.
    #[global] Hint Rewrite find_concat : var_db.

    Lemma find_setminus : forall A X T (M : t T),
      find A (Actor.Map.setminus X M)
      = if Actor.Map.FSetProofs.in_dec A X
        then Var.Map.empty _
        else find A M.
  Proof.
    intros.
    unfold find.
    Actor.simplify.
    destruct (Actor.Map.FSetProofs.in_dec A X); auto.
  Qed.
  #[global] Hint Rewrite find_setminus : var_db.

  Lemma mapsto_find : forall T A D (M : t T),
    Actor.Map.MapsTo A D M ->
    find A M = D.
  Proof.
    intros T A D M H.
    Actor.reflect_find.
    unfold find.
    rewrite H. auto.
  Qed.

  Lemma find_empty : forall T A,
    find A (Actor.Map.empty (Var.Map.t T)) = Var.Map.empty _.
  Proof.
    intros.
    unfold find. Actor.simplify.
  Qed.
  #[global] Hint Rewrite find_empty : var_db.



  Lemma find_singleton : forall {T} (m : Var.Map.t T) A,
    Var.Map.Equal
      (ChorEnv.find A (Actor.Map.singleton A m))
      m.
  Proof.
    intros. unfold Actor.Map.singleton.
    Var.simplify. Actor.simplify.
  Qed.
  #[global] Hint Rewrite @find_singleton : var_db.

  Lemma find_singleton' : forall {T} (m : Var.Map.t T) A B,
    Var.Map.Equal
      (ChorEnv.find A (Actor.Map.singleton B m))
      (if Actor.eq_dec A B then m else Var.Map.empty _).
  Proof.
    intros. unfold Actor.Map.singleton.
    Var.simplify.
  Qed.
  #[global] Hint Rewrite @find_singleton' : var_db.


  (* Empty_except *)

  #[global] Instance EmptyExceptProper : forall A,
    Proper (Actor.FSet.Equal ==> Equal ==> iff) (@EmptyExcept A).
  Admitted.

  (* Partition *)
  

  #[global] Instance PartitionProper : forall A,
      Proper (Equal ==> Equal ==> Equal ==> iff) (@Partition A).
  Admitted.

  #[global] Instance PartitionListProper : forall A,
      Proper (@Equal A ==> SetoidList.eqlistA Equal ==> iff) (@PartitionList A).
  Admitted.

    (** Properties of ChorEnv.add *)
      
    Global Instance add_Proper : forall T, Proper (eq ==> eq ==> eq ==> Equal ==> Equal) (@add T).
    Proof.
      intros T ? A ? ? x ? ? tau ? G1 G2 HG; subst.
      unfold add.
      unfold Equal in *. intros B.
      simplify.
      rewrite HG.
      reflexivity.
    Qed.

    Global Instance actor_add_Proper : forall T, 
      Proper  (eq ==> @Var.Map.Equal T ==> Equal ==> @Equal T)
              (@Actor.Map.add (Var.Map.t T)).
    Proof.
      intros T ? A ? D1 D2 HD T1 T2 HT; subst.
      intros B.
      Var.simplify.
      Actor.Map.Tactics.compare B A; auto.
    Qed.

  (* singleton, concat, domain, setminus, remove, add, In, MapsTo, empty, Empty, disjoint, partition *)

    (* Properties of Equal *)

    Global Instance Equal_refl : forall T, Reflexive (@Equal T).
    Proof.
      intros T x.
      intros B. reflexivity.
    Qed.

    Global Instance Equal_symm : forall T, Symmetric (@Equal T).
    Proof.
      intros T env1 env2 Heq.
      intros B. symmetry. apply Heq.
    Qed.

    Global Instance Equal_trans : forall T, Transitive (@Equal T).
    Proof.
      intros T env1 env2 env3 H1 H2.
      intros B.
      rewrite H1. apply H2.
    Qed.

    Lemma actor_map_Equal : forall T (M1 M2 : t T),
      Actor.Map.Equal M1 M2 -> Equal M1 M2.
    Proof.
      intros T M1 M2 Heq.
      intros B. unfold find.
      rewrite Heq. reflexivity.
    Qed.

    Lemma actor_map_Equal' : forall T (M1 M2 N1 N2 : t T),
      Actor.Map.Equal M1 M2 ->
      Actor.Map.Equal N1 N2 ->
      Equal M1 N1 ->
      Equal M2 N2.
    Proof.
      intros T M1 M2 N1 N2 HeqM HeqN Heq.
      apply actor_map_Equal in HeqM.
      apply actor_map_Equal in HeqN.
      rewrite <- HeqM.
      rewrite <- HeqN.
      auto.
    Qed.

    Global Instance Equal_Proper : forall T, Proper (Actor.Map.Equal ==> Actor.Map.Equal ==> iff) (@Equal T).
    Proof.
      intros T M1 M2 HM N1 N2 HN.
      split; intros.
      eapply actor_map_Equal'; eauto.
      eapply actor_map_Equal'; eauto; symmetry; auto.
    Qed.

    (** Properties of remove *)

    Global Instance remove_Proper : forall T, Proper (eq ==> eq ==> Equal ==> Equal) (@remove T).
    Proof.
      intros T ? A ? ? x ? G1 G2 HG; subst.
      unfold remove.
      unfold Equal in *. intros B.
      simplify.
      rewrite HG.
      reflexivity.
    Qed.


    Global Instance actor_remove_Proper : forall T, 
      Proper  (eq ==> Equal ==> @Equal T)
              (@Actor.Map.remove (Var.Map.t T)).
    Proof.
      intros T ? A ? T1 T2 HT; subst.
      intros B.
      Var.simplify.
      Actor.Map.Tactics.compare B A; auto.
      reflexivity.
    Qed.

    (** Properties of MapsTo *)

    Global Instance MapsTo_Proper : forall T,
        Proper (eq ==> eq ==> eq ==> Equal ==> iff) (@MapsTo T).
    Proof.
      intros T ? A ? ? x ? ? tau ? G1 G2 HG; subst.
      unfold MapsTo.
      rewrite HG.
      reflexivity.
    Qed.

    Lemma MapsTo_add : forall T A x (tau : T) G,
      ChorEnv.MapsTo A x tau G ->
      ChorEnv.Equal (ChorEnv.add A x tau G)
                    G.
    Proof.
      intros T A x tau G H.
      unfold ChorEnv.Equal.
      unfold Actor.Map.Equiv, ChorEnv.add, ChorEnv.MapsTo, ChorEnv.find in *.
      intros B.
      Actor.simplify.
      destruct (Actor.Map.find A G) as [D | ] eqn:Hfind;
        Var.simplify.
      Var.solve.
    Qed.


    (* singleton, concat, domain, setminus, remove, add, In, MapsTo, empty, Empty, disjoint, partition *)



    (* ChorEnv + singleton *)


  (** Facts about Empty *)

    Lemma Empty_empty : forall T (G : t T),
      Empty G ->
      Equal G (Actor.Map.empty _).
    Proof.
      intros T G H. unfold Empty in H. unfold Equal.
      intros A. rewrite H.
      rewrite find_empty.
      reflexivity.
    Qed.

    Lemma Empty_find : forall T (G : t T) A,
      Empty G ->
      Var.Map.Equal (find A G) (Var.Map.empty _).
    Proof.
      intros T G A H. apply H.
    Qed.

    Global Instance EmptyProper : forall T,
        Proper (ChorEnv.Equal ==> iff) (@ChorEnv.Empty T).
    Proof.
      intros T G1 G2 HG.
      split; intros Hempty.
      * intros A. rewrite <- HG. auto.
      * intros A. rewrite HG. auto.
    Qed.

    Lemma empty_Empty : forall T (G : t T),
      Equal G (Actor.Map.empty _) ->
      Empty G.
    Proof.
      intros.
      rewrite H.
      unfold Empty.
      intros.
      rewrite find_empty.
      reflexivity.
    Qed.
  (* Interaction between add/remove/empty*)

    Lemma ce_add_empty : forall T (m : ChorEnv.t T) A,
      ChorEnv.Equal
        (Actor.Map.add A (Var.Map.empty _) m)
        (Actor.Map.remove A m).
    Proof.
      intros T m A.
      intros B. ChorEnv.simplify.
    Qed.
    #[global] Hint Rewrite ce_add_empty : var_db.

    Lemma addadd1 : forall {T} A (D : ChorEnv.t T) Delta x tau,
        ChorEnv.Equal (Actor.Map.add A Delta (ChorEnv.add A x tau D)) (Actor.Map.add A Delta D).
    Proof.
      intros.
      unfold ChorEnv.add.
      Actor.simplify. 
    Qed.
    #[global] Hint Rewrite @addadd1 : var_db.

    Lemma addadd2 : forall {X : Type} A (T : ChorEnv.t X) Theta1 Theta2,
        ChorEnv.Equal (Actor.Map.add A Theta1 (Actor.Map.add A Theta2 T)) 
                      (Actor.Map.add A Theta1 T).
    Proof.
      intros.
      Actor.simplify.
    Qed.
    #[global] Hint Rewrite @addadd2 : var_db.


    Lemma find_add_env : forall {X : Type} A (CE : ChorEnv.t X),
        ChorEnv.Equal (Actor.Map.add A (ChorEnv.find A CE) CE) CE.
    Proof.
      intros X A CE B.
      ChorEnv.simplify.
    Qed.
    #[global] Hint Rewrite @find_add_env : var_db.


    Lemma remove_empty : forall A x T,
      ChorEnv.Equal (ChorEnv.remove A x (Actor.Map.empty (Var.Map.t T))) (Actor.Map.empty _).
    Proof.
      intros. intros B. ChorEnv.simplify.
    Qed.
    #[global] Hint Rewrite remove_empty : var_db.


    Lemma actor_remove_empty : forall A,
        ChorEnv.Equal (Actor.Map.remove A (Actor.Map.empty (Var.Map.t nat))) (Actor.Map.empty _).
    Proof. intros. ChorEnv.simplify. Qed.
    #[global] Hint Rewrite actor_remove_empty : var_db.


    Lemma ce_actor_add_neq_sym : forall A B X DA DB (T : ChorEnv.t X),
      A <> B ->
      ChorEnv.Equal (Actor.Map.add A DA (Actor.Map.add B DB T))
                    (Actor.Map.add B DB (Actor.Map.add A DA T)).
    Proof.
      intros.
      intros D.
      ChorEnv.simplify.
    Qed.


    Lemma ce_actor_remove_add : forall {X} A D (m : ChorEnv.t X),
      ChorEnv.Equal (Actor.Map.remove A (Actor.Map.add A D m))
                    (Actor.Map.remove A m).
    Proof.
      intros. intros B. ChorEnv.simplify.
    Qed.
    #[global] Hint Rewrite @ce_actor_remove_add : var_db.


  (* find, add, remove, mapsto, epr*)


  Ltac reflect_find :=
    repeat match goal with
    | [ H : Actor.Map.MapsTo ?A ?D ?M |- _ ] =>
      apply mapsto_find in H;
      rewrite H in *
    | [ H : Empty _ |- _ ] =>
      apply Empty_empty in H;
      rewrite H in *
    | [ |- Empty _ ] =>
      let A := fresh "A" in
      intros A
    | [ |- Equal _ _ ] =>
      let A := fresh "A" in
      intros A
    end.
  Ltac solve := reflect_find; simplify.

  Ltac reflect_partition :=
    repeat match goal with
    | [ H : ChorEnv.PartitionList _ _ |- _ ] =>
      inversion H; subst; clear H
    end;
    Var.Map.Tactics.reflect_partition'.
  Ltac specialize_partition A :=
    repeat match goal with
    | [ H : ChorEnv.PartitionList _ _ |- _ ] =>
      inversion H; subst; clear H
    | [ H : ChorEnv.Partition _ _ _ |- _ ] =>
      specialize (H A)
    end.
  Ltac specialize_with A :=
    repeat match goal with
    | [ H : ChorEnv.PartitionList _ _ |- _ ] =>
      inversion H; subst; clear H
    | [ H : ChorEnv.Partition _ _ _ |- _ ] =>
      specialize (H A)
    | [ H : ChorEnv.EmptyExcept _ _ |- _ ] => specialize (H A)
    | [ H : ChorEnv.Empty _ |- _ ] => specialize (H A)
    end.

  (** Properties of epr *)

  
  Lemma chor_epr_eq : forall T2 T1 T1' A B cfg cfg' q1 q2,
    ChorEnv.epr A B T1 cfg = (q1, q2, T1', cfg') ->
    ChorEnv.Equal T1 T2 ->
    exists T2', ChorEnv.Equal T2' T1' /\ ChorEnv.epr A B T2 cfg = (q1, q2, T2', cfg').
  Proof.
    intros ? ? ? ? ? ? ? ? ? Hepr HT.
    unfold epr in *.
    destruct (Config.epr_cfg cfg) as [[q1' q2'] cfg0] eqn:Hcfg.
    remember (Var.fresh (find A T2)) as x eqn:Hx.
    replace (Var.fresh (find A T1)) with x in *.
    2:{ subst. rewrite HT. auto. }
    remember (Var.fresh (find B (add A x q1' T1))) as y eqn:Hy.
    replace ((Var.fresh (find B (add A x q1' T2)))) with y in *.
    2:{ subst. rewrite HT. auto. }

    inversion Hepr; subst; clear Hepr.
    eexists. split.
    2:{ reflexivity. }
    rewrite HT. reflexivity.
  Qed.

  Lemma epr_Proper : Proper (eq ==> eq ==> ChorEnv.Equal ==> eq ==> RelationPairs.RelProd (RelationPairs.RelProd eq ChorEnv.Equal) eq) ChorEnv.epr.
  Proof.
    intros ? A ? ? B ? T1 T2 HT ? cfg ?; subst.
    unfold ChorEnv.epr.
    split; split; simpl; unfold RelationPairs.RelCompFun; simpl; auto.
    * rewrite HT. reflexivity.
  Qed.


    (** Properties of WellScoped *)


    Global Instance WellScopedProper : Proper (ChorEnv.Equal ==> eq ==> iff) WellScoped.
    Proof.
      intros T1 T2 HT ? cfg ?; subst.
      split; intros HWS;
        intros A; specialize (HWS A);
        specialize (HT A);
        rewrite HT in *; auto.
    Qed.


    Lemma ws_partition : forall M M1 M2 cfg,
        Config.WellScoped M cfg ->
        Var.Map.Partition M M1 M2 ->
        Config.WellScoped M1 cfg.
    Proof.
      intros M M1 M2 cfg [H H'] Hpart.
      split; auto.
      intros x Hin.
      apply H'.
      Var.Map.Tactics.reflect_partition.
      Var.simplify.
    Qed.


    Lemma ws_partition_env : forall A T ThetaA1 ThetaA2 cfg,
        WellScoped T cfg ->
        Var.Map.Partition (ChorEnv.find A T) ThetaA1 ThetaA2 ->
        WellScoped (Actor.Map.add A ThetaA1 T) cfg.
    Proof.
      intros A T ThetaA1 ThetaA2 cfg Hws Hpart.
      intros B. ChorEnv.simplify.
      eapply ws_partition; eauto.
    Qed.


    (*From QuantumLib Require Import Matrix Pad Quantum.*)
    Lemma WF_Matrix_epr : forall A B T cfg q1 q2 T0 cfg',
      ChorEnv.epr A B T cfg = (q1, q2, T0, cfg') ->
      WF_Matrix (Config.qstate cfg) ->
      WF_Matrix (Config.qstate cfg').
    Proof.
      intros A B T cfg q1 q2 T0 cfg' H HWF.
      inversion H; subst; clear H. simpl.
      assert (WF_Matrix EPRpair).
      { apply WF_EPRpair. }
      remember (EPRpair × (EPRpair †)) as rho eqn:Hrho.
      assert (WF_Matrix rho).
      { subst. auto with wf_db. }
      apply WF_kron; auto.
      {
        repeat rewrite Nat.add_0_r.
        repeat rewrite double_pow.
        replace 4%nat with (2^2)%nat by auto.
        rewrite <- Nat.pow_add_r.
        f_equal.
        lia.
      }
      {
        repeat rewrite Nat.add_0_r.
        repeat rewrite double_pow.
        replace 4%nat with (2^2)%nat by auto.
        rewrite <- Nat.pow_add_r.
        f_equal.
        lia.
      }
    Qed.
  Close Scope R_scope.


  Lemma WellScoped_epr : forall A B T cfg q1 q2 T0 cfg',
    ChorEnv.epr A B T cfg = (q1, q2, T0, cfg') ->
    A <> B ->
    WellScoped T cfg ->
    WellScoped T0 cfg'.
  Proof.
    intros A B T cfg q1 q2 T0 cfg' H Hneq HWS.
    intros D.
    specialize (HWS D).
    destruct HWS as [HWF HWS].
    split.
    * eapply WF_Matrix_epr; eauto.
    * intros y Hy.
      inversion H; subst; clear H.
      autorewrite with var_db in Hy.
      Actor.Map.Tactics.compare D B; subst; simpl.
      { (* D = B *)
        ChorEnv.simplify.
        destruct Hy as [Hy | Hy]; subst.
        { (* y = S (dim cfg) *)
          lia.
        }
        {
          (* y ∈ find D T *)
          apply HWS in Hy.
          lia.
        }
      }
      Actor.Map.Tactics.compare D A; subst; simpl.
      { (* D = A *)
        ChorEnv.simplify.
        destruct Hy as [Hy | Hy]; subst.
        { (* y = dim cfg *)
          lia.
        }
        {
          (* y ∈ find D T *)
          apply HWS in Hy.
          lia.
        }
      }
      { (* D <> A, D <> B *)
        apply HWS in Hy; auto.
      }
  Qed.

  (* FLAG: rewrite not working despite all necessary proper instances? *)
  Global Instance dominusProper : forall T, Proper (Equal ==> Equal ==> Equal) (@dominus T).
  Proof.
    intros T CE1 CE1' ? CE2 CE2' ?.
    unfold dominus.
  Admitted.

