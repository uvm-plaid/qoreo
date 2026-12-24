

From Qoreo.Base Require Var Actor Config ChorEnv.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo.Choreography Require Choreography.
From Qoreo.Network Require Import Network Shape.

From Stdlib Require Import Structures.Equalities.
From Stdlib Require Import Program.Equality.
From Stdlib Require Import Logic.
From Stdlib Require Import Logic.Decidable.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Setoid.
From Stdlib Require Import Morphisms (* for Proper *).

Module Choreography := Choreography.Choreography.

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

From Stdlib Require Lists.List.
Import List.ListNotations.
Open Scope list_scope.
Require Import Stdlib.Structures.Equalities.
Import Actor.Map.Tactics.



(* TODO: can move this to Choreography.v *)



Module Process.

    
    Fixpoint epp (A : Actor.t) (c : Choreography.t) (s : Shape.t) : Network.Process.t :=
    match c with

    | Choreography.Loc B e =>
        if Actor.eq_dec A B
        then Process.Ret e
        else Process.Ret Expr.Unit

    | Choreography.Unit => Process.Ret Expr.Unit

    | Choreography.Pair C1 C2 =>
        match s with
        | Shape.Pair s1 s2 =>
            Process.Pair (epp A C1 s1) (epp A C2 s2)
        | _ => (* not well-typed *) Process.Ret Expr.Unit 
        end

    | Choreography.LetIn p C1 C2 =>
        if Actor.Map.FSetProofs.in_dec A (Choreography.actors C1)
        then Process.LetIn (Pattern.epp A p)
                           (epp A C1 (Shape.Pattern.shape p))
                           (epp A C2 s)
        else epp A C2 s

    | Choreography.Send B1 e B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret e
        else Process.Send e B2
        else if Actor.eq_dec A B2
        then Process.Receive B1
        else Process.Ret Expr.Unit

    | Choreography.EPR B1 B2 =>
        if Actor.eq_dec A B1
        then if Actor.eq_dec A B2
        then Process.Ret
            (Expr.Unitary Config.Unitary.CNOT
                (Expr.Pair (Expr.Unitary Config.Unitary.H (Expr.New (Expr.Bit false)))
                    (Expr.New (Expr.Bit false))))
        else Process.Pair (Process.EPR B2) (Process.Ret Expr.Unit)
        else if Actor.eq_dec A B2
        then Process.Pair (Process.Ret Expr.Unit) (Process.EPR B1)
        else Process.Pair (Process.Ret Expr.Unit) (Process.Ret Expr.Unit)

    | Choreography.If B e C1 C2 =>
        let tgts := Actor.FSet.remove B (Actor.FSet.union (Choreography.actors C1) (Choreography.actors C2)) in
        if Actor.eq_dec A B
        then Process.SendIf e tgts (epp A C1 s) (epp A C2 s)
        else if Actor.Map.FSetProofs.in_dec A tgts
        then Process.ReceiveIf B (epp A C1 s) (epp A C2 s)
        else (*Process.Unit*) (* depends on structure of the return type of C1/C2 *)
        Shape.Process.unit s

    end.

    Lemma well_typed_unit : forall tau G D T s A,
      Var.Map.Empty D ->
      Var.Map.Empty T ->
      s = Shape.Typ.shape tau ->
      ~ Actor.FSet.In A (Choreography.Typ.actors tau) ->
      Network.Process.WellTyped G D T (Shape.Process.unit s) (Typ.epp A tau).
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

    Lemma project_nonparticipant_pattern_to_unit : forall p s A,
      Shape.Pattern.WellFormed p s ->
      ~ Actor.FSet.In A (Choreography.Pattern.actors p) ->
      Pattern.epp A p = Shape.Pattern.unit s.
    Proof.
      intros ? ? ? HWF.
      induction HWF; intros Hin; simpl in *; auto.
      * Actor.simplify.
      * Actor.simplify.
        rewrite IHHWF1, IHHWF2; auto.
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


    Lemma in_typ_in_chor : forall G D T C tau A,
    Choreography.WellTyped G D T C tau ->
    Actor.FSet.In A (Choreography.Typ.actors tau) ->
    Actor.FSet.In A (Choreography.Choreography.actors C).
    Proof.
    intros G D T C tau A HWT.
    induction HWT; simpl; intros Hin;
        Actor.simplify.
    Qed.

    Lemma in_typ_in_pat_iff : forall G D p tau A,
    Choreography.Pattern.WellTyped G D p tau ->
    Actor.FSet.In A (Choreography.Typ.actors tau)
    <->
    Actor.FSet.In A (Choreography.Pattern.actors p).
    Proof.
    intros G D p tau A HWT.
    induction HWT; simpl; Actor.simplify.
    Qed.


    Lemma well_typed_not_in_empty : forall G D T C tau A,
        Choreography.WellTyped G D T C tau ->
        ~ Actor.FSet.In A (Choreography.actors C) ->
        Var.Map.Empty (ChorEnv.find A D)
        /\
        Var.Map.Empty (ChorEnv.find A T).
    Proof.
        intros ? ? ? ? ? ? HWT.
        induction HWT; intros Hin; simpl in *;
        Actor.simplify.
        * destruct IHHWT1 as [? ?]; auto.
        destruct IHHWT2 as [? ?]; auto.
        inversion H; subst; clear H (* extends *).

        ChorEnv.specialize_with A.
        split;
            (erewrite <- Var.Map.Proofs.partition_empty_components_iff;
                [ | eauto]);
                split; auto.

        (* WTS D2!A is empty *)
        (* Know D2'!A is empty and D2' == D2 ++ D0*)
        rename H7 into HD2'.
        erewrite <- Var.Map.Proofs.partition_empty_components_iff in HD2'; eauto.
        destruct HD2'; auto.

        * split.
        + apply H0. Actor.simplify.
        + apply H1. Actor.simplify.
        * ChorEnv.specialize_with A.
        split; Var.solve.
        * destruct IHHWT1 as [? ?]; auto.
        destruct IHHWT2 as [? ?]; auto.

        ChorEnv.specialize_with A.
        split;
            (erewrite <- Var.Map.Proofs.partition_empty_components_iff;
                [ | eauto]);
                split; auto.
        * split.
        + apply H0. Actor.simplify.
        + apply H1. Actor.simplify.
        * ChorEnv.specialize_with A.
        split; Var.solve.
        * destruct IHHWT1 as [? ?]; auto.
        destruct IHHWT2 as [? ?]; auto.

        ChorEnv.specialize_with A.
        split;
            (erewrite <- Var.Map.Proofs.partition_empty_components_iff;
                [ | eauto]);
                split; auto.
        { Var.simplify. Actor.simplify. auto with var_db. }
        { Var.simplify. Actor.simplify. auto with var_db. }
    Qed.


    Lemma pat_well_typed_not_in_empty : forall G D p tau A,
        Choreography.Pattern.WellTyped G D p tau ->
        ~ Actor.FSet.In A (Choreography.Pattern.actors p) ->
        Var.Map.Empty (ChorEnv.find A G)
        /\
        Var.Map.Empty (ChorEnv.find A D).
    Proof.
        intros G D p tau A HWT.
        induction HWT; intros Hin; simpl in *;
        Actor.simplify.
        * split.
          + apply H. Actor.simplify.
          + apply H0. Actor.simplify.
        * ChorEnv.specialize_with A.
          rewrite H, H0.
          split; auto with var_db.
        * apply IHHWT1 in H1.
          apply IHHWT2 in H2.
          destruct H1; destruct H2.
          ChorEnv.specialize_with A.
          Var.Map.Tactics.reflect_partition.
          Var.Map.Tactics.rewrite_map (ChorEnv.find A G). 
          Var.Map.Tactics.rewrite_map (ChorEnv.find A D).
          Var.simplify.
          Var.Map.Tactics.rewrite_map (ChorEnv.find A G1). 
          Var.Map.Tactics.rewrite_map (ChorEnv.find A G2).
          Var.Map.Tactics.rewrite_map (ChorEnv.find A D1).
          Var.Map.Tactics.rewrite_map (ChorEnv.find A D2).
          split; Var.simplify; split; auto with var_db.
    Qed.

    Lemma WT_EPP : forall G D T C τ,
    Choreography.WellTyped G D T C τ ->
    forall s, s = Shape.Typ.shape τ ->
    forall A,
    Process.WellTyped (ChorEnv.find A G) (ChorEnv.find A D) (ChorEnv.find A T) (epp A C s) (Typ.epp A τ).
    Proof.
    intros G D T C τ HWT.
    induction HWT; intros s Hs A0;
        subst; simpl in *;
        try discriminate.
    * inversion H; subst; clear H. (* extends *)
      destruct (Actor.Map.FSetProofs.in_dec A0 (Choreography.actors C1))
        as [Hin0 | Hin0].
      +
        eapply Process.WTLetIn; eauto.
        {
            eapply IHHWT1; auto.
            erewrite Shape.Pattern.wf_eq; eauto.
            eapply Shape.Pattern.well_typed_well_formed; eauto.
        }
        {
            econstructor; eauto.
            { apply Pattern.WT_epp; eauto. }
            rewrite H4. autorewrite with var_db.
            erewrite find_remove_domain; eauto.
            Var.simplify.
            intros z.
            Var.simplify.
            destruct (Var.Map.find z (ChorEnv.find A0 Γ0))
            eqn:HfindΓ0; auto.
            destruct (Var.Map.FSetProofs.in_dec z (Var.Map.domain (ChorEnv.find A0 Γ0))) as [Hin | Hnin]; auto.
            {
            (* contradiction *)
            exfalso.
            rewrite Var.Map.Proofs.domain_In in Hin.
            rewrite Var.Map.Properties.F.in_find_iff in Hin.
            contradiction.
            }
        }
      + ChorEnv.specialize_with A0.
        assert (Hintau : ~ Actor.FSet.In A0 (Choreography.Typ.actors tau)).
        {
          intros Hin.
          eapply in_typ_in_chor in Hin; eauto.
        }
        assert (HInp : ~ Actor.FSet.In A0 (Choreography.Pattern.actors p)).
        { erewrite <- in_typ_in_pat_iff; eauto. }

        eapply well_typed_not_in_empty in Hin0; eauto.
        destruct Hin0 as [HinD HinT].
        Var.simplify.
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 D1).
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 T1).
        Var.simplify.

        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 D).
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 T).

        assert (Hp0 : Var.Map.Empty (ChorEnv.find A0 Γ0) /\ Var.Map.Empty (ChorEnv.find A0 Δ0)).
        {
            eapply pat_well_typed_not_in_empty; eauto.
        }
        destruct Hp0 as [HΓ0 HΔ0].


        Var.simplify.
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 Δ0).
        Var.simplify.
        rewrite <- H3.
        assert (HG' : Var.Map.Equal (ChorEnv.find A0 G) (ChorEnv.find A0 G')).
        {
          rewrite H4.
          rewrite ChorEnv.find_concat_env.
          erewrite find_remove_domain; eauto.
          Var.simplify.
          rewrite HΓ0.
          rewrite HΔ0.
          Var.simplify.
        }
        rewrite HG'.
        
        eapply IHHWT2; auto.
      
        
    * (* Ret *)
        Actor.Map.Tactics.compare A0 A; try discriminate.
        2:{ constructor. constructor.
        apply H0. Actor.simplify.
        apply H1. Actor.simplify.
        }
        constructor; auto.
    * repeat constructor; auto.
        { specialize (H A0). Var.solve. }
        { specialize (H0 A0). Var.solve. }
    * econstructor; eauto.
    
    * Actor.Map.Tactics.compare A0 A;
        Actor.Map.Tactics.compare A0 B.
        { (* A0 = A = B *)
        constructor; auto.
        }
        { (* A = A0 ≠ B *)
        econstructor; eauto.
        }
        { (* A ≠ A0 = B *)
        subst.
        econstructor; eauto.
        { apply H0. Actor.simplify. } 
        { apply H1. Actor.simplify. } 
        }
        { (* A ≠ A0 ≠ B *)
        repeat constructor.
        { apply H0. Actor.simplify. } 
        { apply H1. Actor.simplify. } 
        }
    * Actor.Map.Tactics.compare A0 A;
        Actor.Map.Tactics.compare A0 B; subst;
        try eapply Process.WTPair
            with (Δ2 := Var.Map.empty _) 
                (Δ1 := Var.Map.empty _)
                (Θ2 := Var.Map.empty _)
                (Θ1 := Var.Map.empty _);
        repeat match goal with
        | [ |- Process.WellTyped _ _ _ _ _ ] =>
            constructor; Var.solve
        | [ |- Expr.WellTyped _ _ _ _ _ ] =>
            constructor; Var.solve
        | [ H : ChorEnv.Empty ?M
            |- Var.Map.Partition (ChorEnv.find ?X ?M) _ _ ] =>
            rewrite (H X); auto with var_db
        end.

    (*
        (* self-EPR *)
        apply Expr.WTPair
        with (Δ1 := Var.Map.empty _)
            (Δ2 := Var.Map.empty _)
            (Θ1 := Var.Map.empty _)
            (Θ2 := Var.Map.empty _).
        3:{ specialize (H B). rewrite H.
            auto with var_db.
        }
        3:{
        specialize (H0 B). rewrite H0.
        auto with var_db.
        }
        2:{
        constructor. constructor; auto with var_db.
        }
        {
        constructor; auto.
        constructor; auto.
        constructor; auto with var_db.
        }
    *)

    * (* IF *)
        ChorEnv.specialize_partition A0.
        Actor.Map.Tactics.compare A0 A.
        { (* A0 = A *)
        econstructor; eauto;
            ChorEnv.simplify.
        }
        (* A0 <> A *)
        unfold Actor.Map.singleton in *.
        ChorEnv.simplify.
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 D).
        Var.Map.Tactics.rewrite_map (ChorEnv.find A0 T).
        destruct (Actor.Map.FSetProofs.in_dec A0 (Actor.FSet.remove A (Actor.FSet.union (Choreography.actors C1) (Choreography.actors C2))))
        as [Hin | Hin].
        { (* in *)
        econstructor; eauto.
        }
        {
          assert (Hin1 : ~ Actor.Map.S.In A0 (Choreography.actors C1)).
          { intros Hin0. apply Hin. Actor.simplify. }
          assert (Hin2 : ~ Actor.Map.S.In A0 (Choreography.actors C2)).
          { intros Hin0. apply Hin. Actor.simplify. }
          clear Hin.
          assert (Hctx : Var.Map.Empty (ChorEnv.find A0 D') /\ Var.Map.Empty (ChorEnv.find A0 T')).
          {
            eapply well_typed_not_in_empty; eauto.
          }
          destruct Hctx as [HD' HT'].
          
          eapply well_typed_unit; auto.
          { 
            intros Hin.
            eapply in_typ_in_chor in Hin; eauto.
          }
        }
    Qed.

End Process.

Module Network.

    (* EPP_N C' N' means that
      epp A C' -eps-> N'[A] for every A. *)
    Inductive EPP_N (s : Shape.t) C : Network.t -> Prop :=
    | EPP_N_empty : forall N,
    Actor.Map.Empty N ->
    EPP_N s C N
    | EPP_N_add : forall A PA N,
    Actor.Map.MapsTo A PA N ->
    Process.Equiv PA (Process.epp A C s) ->
    EPP_N s C (Actor.Map.remove A N) ->
    EPP_N s C N.


End Network.

From Qoreo Require Base.Config.
Module Label.
    (* Only used for proofs *)
    Import Base.Config.
    
    (* self-EPRs are now ruled out 
    (* a sequence of steps that can happen
       when a self-EPR operation happens *)
    Definition self_epr_steps T ρ : list Process.Label.t :=
      match Config.new false T ρ with
      | (q1,T1,ρ1) => (*ρ ⊗ ∣0⟩⟨0∣*)
        let ρH :=  (*ρ ⊗ ∣+⟩⟨+∣*)
          Config.apply_gate Config.Unitary.H [q1] T1 ρ1 in
        match Config.new false T1 ρH with
        | (q2,T2,ρ2) => (*ρ1 ⊗ ∣0⟩⟨0∣*)
          let ρ' := Config.apply_gate Config.Unitary.CNOT [q1;q2] T2 ρ2 in

            [(* init q1 *) Process.Label.Internal T ρ T1 ρ1;
            (* H q1 *) Process.Label.Internal T1 ρ1 T1 ρH;
            (* init q2 *) Process.Label.Internal T1 ρH T2 ρ2;
            (* CNOT q1 q2 *) Process.Label.Internal T2 ρ2 T2 ρ'
            ]
        end
      end.
      *) 

    (* Assume T and T' will differ only via the new references *)
    Definition find_epr_refs (A B : Actor.t) T ρ (T' : ChorEnv.t nat) (ρ' : Config.t) :=
        match ChorEnv.epr A B T ρ with
        | (q1,q2,_,_) => (q1,q2)
        end.

    Definition epp A T ρ T' ρ' (l : Choreography.Label.t) : option Process.Label.t :=
      (* find q1 and q2 as the difference between T and T' *)
      match l with
        | Choreography.Label.Loc B =>
            if Actor.eq_dec A B
            then Some (Process.Label.Internal (ChorEnv.find A T) ρ (ChorEnv.find A T') ρ')
            else None

        | Choreography.Label.Send B1 e B2 =>
            if Actor.eq_dec A B1 
            then if Actor.eq_dec A B2
            then (* A = B1 = B2 *) None
            else (* A = B1 ≠ B2 *)
            Some (Process.Label.Send e B2)
            else if Actor.eq_dec A B2
            then (* A = B2 ≠ B1 *)
            Some (Process.Label.Receive B1 e)
            else (* A ≠ B1, A ≠ B2 *)
            None

        | Choreography.Label.EPR B1 B2 =>
            let (q1,q2) := find_epr_refs B1 B2 T ρ T' ρ' in
            if Actor.eq_dec A B1
            then if Actor.eq_dec A B2
            then (* self-epr -- does not happen *) None
            else (* A = B1 *) Some (Process.Label.EPR B2 q1)
            else if Actor.eq_dec A B2
            then Some (Process.Label.EPR B1 q2)
            else None

        | Choreography.Label.Epsilon => None
        
        | Choreography.Label.If B b tgts =>
            if Actor.eq_dec A B
            then Some (Process.Label.SendIf b tgts)
            else if Actor.Map.FSetProofs.in_dec A tgts
            then Some (Process.Label.ReceiveIf b B)
            else None

        end.

    Lemma epp_nonempty_in : forall D0 T cfg T' cfg' l,
      EPP.Label.epp D0 T cfg T' cfg' l <> None ->
      Actor.FSet.In D0 (Choreography.Label.actors l).
    Proof.
      intros; destruct l; simpl in *;
        Actor.simplify.
      destruct (Actor.Map.FSetProofs.in_dec D0 t0) as [Hin | Hin]; 
        try contradiction.
      right; auto.
    Qed.

End Label.