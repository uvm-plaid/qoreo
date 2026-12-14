From Qoreo.Base Require Import Var.
From Stdlib Require Export
  FSets.FMapList FSets.FSetList FSets.FMapFacts OrderedType OrderedTypeEx.
From QuantumLib Require Export Matrix Pad Quantum.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo Require Export Expr.Typecheck.
Export Var.Map.Tactics.

Definition dominus {X} (m1 m2 : Var.Map.t X) := (Var.Map.setminus (Var.Map.domain m2) m1).

Definition submap {X} (m1 m2 : Var.Map.t X) := Var.Map.Partition m2 (dominus m1 m2) m2.

Lemma submap_trans : forall {X} (m1 m2 m3 : Var.Map.t X),
    submap m1 m2 -> submap m2 m3 -> submap m1 m3.
Proof.
Admitted.

Lemma dominus_self : forall {X} (m : Var.Map.t X), Var.Map.Empty (dominus m m).
Proof.
Admitted.

Lemma submap_refl : forall {X} (m : Var.Map.t X), submap m m.
Proof.
  intros.
  unfold submap.
  rewrite (Var.Map.Proofs.empty_map_equal (dominus m m) (dominus_self m)).
  apply Var.Map.Proofs.partition_empty_l; auto.
Qed.

Lemma dominus_singleton : forall {X} (m : Var.Map.t X) x t,
    Var.Map.MapsTo x t m -> Var.Map.Singleton x t (dominus m (Var.Map.remove x m)).
Proof.
Admitted.

Lemma dominus_add_comm : forall {X} (m1 m2 : Var.Map.t X) x t,
    ~ Var.Map.In x m2 ->
    Var.Map.Equal (dominus (Var.Map.add x t m1) m2) (Var.Map.add x t (dominus m1 m2)). 
Proof.
Admitted.

Lemma submap_remove : forall {X} (m : Var.Map.t X) x, submap (Var.Map.remove x m) m. 
Proof.
Admitted.

Lemma submap_add : forall {X} (m1 m2 : Var.Map.t X) x t,
     ~ Var.Map.In x m1 -> submap m1 (Var.Map.add x t m2) -> submap m1 m2.
Proof.
Admitted.

Lemma dominus_nin : forall {X} (m1 m2 : Var.Map.t X) x,
    ~ Var.Map.In x m1 -> ~ Var.Map.In x (dominus m1 m2).
Proof.
Admitted.  

Lemma submap_dominus : forall {X} (m1 m2 m3 : Var.Map.t X),
    submap m1 m2 -> submap m2 m3 ->
    Var.Map.Partition (dominus m3 m1) (dominus m3 m2) (dominus m2 m1).
Proof.
Admitted.

Lemma submap_dom_eq : forall {X} (m1 m2 : Var.Map.t X),
    submap m1 m2 -> Var.Map.domain_eqb m1 m2 = true -> m1 = m2.
(* Var.Map.Equal m1 m2. *) (* question: why does Equal work for rewriting with
                              dominus_add_comm but not here? *)            
Proof.                          
Admitted.

Lemma submap_both_dom_eq : forall {X} (m1 m2 m3: Var.Map.t X),
    submap m1 m3 -> submap m2 m3 -> Var.Map.domain_eqb m1 m2 = true -> m1 = m2.
(* Var.Map.Equal m1 m2. *) (* question: why does Equal work for rewriting with
                              dominus_add_comm but not here? *)                   
Proof.                          
Admitted.

Lemma some_maps : forall {X} (m : Var.Map.t X) x t,
    Var.Map.find x m = Some t -> Var.Map.MapsTo x t m.
Proof.
  intros.
Admitted.

Lemma none_nmaps : forall {X} (m : Var.Map.t X) x,
    Var.Map.find x m = None -> ~ Var.Map.In x m.
Proof.
Admitted.

Definition typ_eq (t1 t2 : Typ.t) : Prop := t1 = t2.

(* question: I think a reflection lemma is needed for type equality,
   see, e.g., the If, Fix, App cases. *)
Lemma typ_eqb_eq : forall t1 t2,
    Expr.Typ.eqb t1 t2 = true -> typ_eq t1 t2.
Proof.
  intros.
  dependent induction t1; try discriminate; try reflexivity.
  (* destruct t2; try discriminate; try reflexivity. *)
  
  + unfold eqb in H.
    destruct t2; try discriminate; try reflexivity.
  
  + unfold eqb in H.
    destruct t2; try discriminate; try reflexivity.
  
  + unfold eqb in H.
    destruct t2; try discriminate; try reflexivity.

  + unfold eqb in H.
    fold eqb in H.
    destruct t2; try discriminate; try reflexivity.
    destruct eqb eqn:eqb1 in H.
    destruct eqb eqn:eqb2 in H.
    rewrite (IHt1_1 t2_1 eqb1).
    rewrite (IHt1_2 t2_2 eqb2).
    reflexivity.
    discriminate.
    discriminate.

  + unfold eqb in H.
    fold eqb in H.
    destruct t2; try discriminate; try reflexivity.
    destruct eqb eqn:eqb1 in H.
    destruct eqb eqn:eqb2 in H.
    rewrite (IHt1_1 t2_1 eqb1).
    rewrite (IHt1_2 t2_2 eqb2).
    reflexivity.
    discriminate.
    discriminate.

  + unfold eqb in H.
    fold eqb in H.
    destruct t2; try discriminate; try reflexivity.
    destruct eqb eqn:eqb1 in H.
    rewrite (IHt1 t2 eqb1).
    reflexivity.
    discriminate.
Qed.

Lemma soundness : forall e G D D' T T' t,
    typecheck G D T e = Some {| Df := D'; Tf := T'; tf := t |} ->
    submap D' D /\
      submap T' T /\
      WellTyped G (dominus D D') (dominus T T') e t
.
Proof.
  intros e.
  induction e as [ x | x | ? | x | ? | ? | ? | ? | ? | x y | ? | q | ? | U | x | f x t1 t2| ? ].

  (* Case Var *)
  + intros.
    unfold typecheck in H.
    destruct (Var.Map.find (elt:=Typ.t) x G) eqn:HinG.
    {
      inversion H; subst.
      split.
      { apply submap_refl. }
      split.
      { apply submap_refl. }
      {
        eapply WTCVar.
        apply dominus_self.
        apply dominus_self.
        apply some_maps; auto.
      }
    }
    {
      destruct (Var.Map.find (elt:=Typ.t) x D) eqn:HinD.
      {
        inversion H; subst.
        split.
        {
          apply submap_remove; auto.
        }
        split.
        { apply submap_refl. }
        {
          eapply WTQVar.
          apply none_nmaps; auto.
          apply dominus_singleton; apply some_maps; auto.
          apply dominus_self.
        }
      }
      { discriminate. }
    }

  (* Case LetIn *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H. (* question: nicer way to do this? *)
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      destruct (Var.Map.find x (Df l)) eqn:Hxinl.
      {
        discriminate.
      }
      {
        destruct (typecheck
                      (Var.Map.remove x G)
                      (Var.Map.add x (tf l) (Df l))
                      (Tf l)
                      e2
                 ) eqn:He2TC.
        {
          destruct (Var.Map.find x (Df l0)) eqn:Hxinl0.
          {
            discriminate.
          }
          {
            destruct (IHe1 G D (Df l) T (Tf l) (tf l) He1TC) as [ IHe1D [IHe1T IHe1WT] ].
            destruct (IHe2
                          (Var.Map.remove x G)
                          (Var.Map.add x (tf l) (Df l))
                          (Df l0)
                          (Tf l)
                          (Tf l0)
                          (tf l0)
                          He2TC
                     ) as [ IHe2D [IHe2T IHe2WT] ].

            inversion H; subst; simpl in *.
            apply (submap_add
                     D' (Df l) x (tf l) (none_nmaps D' x Hxinl0)) in IHe2D.            
            split.
            {
              apply (submap_trans D' (Df l) D); auto.
            }
            split.
            {
              apply (submap_trans T' (Tf l) T); auto.     
            }
            {
              eapply WTLetIn.
              {
                eapply IHe1WT.
              }
              {
                pose proof (none_nmaps D' x Hxinl0) as Hnmaps.
                pose proof (dominus_add_comm (Df l) D' x (tf l) Hnmaps) as Hmma.
                rewrite Hmma in IHe2WT.
                eapply IHe2WT.
              }
              {
                apply submap_dominus; auto.
              }
              {
                apply dominus_nin; auto.
                apply none_nmaps; auto.
              }
              {
                apply submap_dominus; auto.
              }
            }
          }
        }
        { discriminate. }
      }
    }
    { discriminate. }

  (* Case Bang *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.
    destruct (typecheck G D T e) eqn:HeTC.
    {
      destruct (Var.Map.domain_eqb (Df l) D && Var.Map.domain_eqb (Tf l) T) eqn:Hdomeq.
      apply Bool.andb_true_iff in Hdomeq. (* convert bool to Prop *)
      destruct Hdomeq as [ HdomeqD HdomeqT ].
        
      inversion H; subst; simpl in *.
      split.
      {
        apply submap_refl.
      }
      split.
      {
        apply submap_refl.        
      }
      {
        eapply WTBang.
        destruct (IHe G D' (Df l) T' (Tf l) (tf l) HeTC)  as [ IHeD [IHeT IHeWT] ].
        {
          rewrite (submap_dom_eq (Df l) D' IHeD HdomeqD) in IHeWT. (* question: see submap_dom_eq *)
          rewrite (submap_dom_eq (Tf l) T' IHeT HdomeqT) in IHeWT. (* question: see submap_dom_eq *)
          auto.
        }
        { apply dominus_self. }
        { apply dominus_self. }
      }
      { discriminate. }
    }
    { discriminate. }

  (* Case LetBang *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      (* question: nicer way to do this field deconstruction? *)
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl.

      (* question: way to repeat tactic? *)
      discriminate.
      discriminate.
      discriminate.
      discriminate.
      discriminate.

      destruct Map.find eqn:HxDl.
      { discriminate. }
      {
        destruct (IHe1 G D Dl T Tl (BANG t0) He1TC) as [ IHe1D [IHe1T IHe1WT] ].
        destruct (IHe2 (Var.Map.add x t0 G) Dl D' Tl T' t H) as [ IHe2D [IHe2T IHe2WT] ].
        split.
        {
          apply (submap_trans D' Dl D); auto.
        }
        split.
        {
          apply (submap_trans T' Tl T); auto.
        }
        {
          eapply WTLetBang.
          {
            eauto.
          }
          {
            eauto.
          }
          {
            apply submap_dominus; auto.
          }
          {
            apply submap_dominus; auto.
          }
          {
            apply dominus_nin; auto.
            apply none_nmaps; auto.
          }
        }
      }
    }
    { discriminate. }

  (* Case Bit *)
  + intros.
    unfold typecheck in H.
    inversion H; subst.
    split.
    apply submap_refl.
    split.
    apply submap_refl.
    
    apply WTBit.
    apply dominus_self.
    apply dominus_self.

  (* Case If *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.
    
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl.
      {
        destruct (typecheck G Dl Tl e2) eqn:He2TC.
        {
          destruct (typecheck G Dl Tl e3) eqn:He3TC.
          {
            destruct (Map.domain_eqb (Df l0) (Df l1) &&
                        Map.domain_eqb (Tf l0) (Tf l1) &&
                        eqb (tf l0) (tf l1)) eqn:HIfCheck.
            {
              inversion H; subst; simpl in *.
              destruct (IHe1 G D Dl T Tl BIT He1TC) as [ IHe1D [IHe1T IHe1WT] ].
              destruct (IHe2 G Dl D' Tl T' t He2TC) as [ IHe2D [IHe2T IHe2WT] ].
              destruct (IHe3 G Dl (Df l1) Tl (Tf l1) (tf l1) He3TC) as [ IHe3D [IHe3T IHe3WT] ].
              apply Bool.andb_true_iff in HIfCheck.
              destruct HIfCheck as [ Htmp Hisbit ].
              apply Bool.andb_true_iff in Htmp.
              destruct Htmp as [ HDdom HTdom ].

              (* question: both the following use = *)
              rewrite <- (submap_both_dom_eq D' (Df l1) Dl IHe2D IHe3D HDdom) in *. 
              rewrite <- (submap_both_dom_eq T' (Tf l1) Tl IHe2T IHe3T HTdom) in *.
              (* question: the following uses hacked type equality *)
              rewrite <- (typ_eqb_eq t (tf l1) Hisbit) in *.
              
              split.
              {
                apply (submap_trans D' Dl D); auto.
              }
              split.
              {
                apply (submap_trans T' Tl T); auto.
              }
              {
                eapply WTIf.
                eauto.
                eauto.
                eauto.
                apply (submap_dominus D' Dl D); auto.
                apply (submap_dominus T' Tl T); auto.
              }
            }
            { discriminate. }
          }
          { discriminate. }
        }
        { discriminate. }
      }
      discriminate.
      discriminate.
      discriminate.
      discriminate.
      discriminate.
    }
    { discriminate. }

  (* Case Unit *)
  + intros.
    unfold typecheck in H.
    inversion H; subst.
    split.
    apply submap_refl.
    split.
    apply submap_refl.

    apply WTUnit.
    apply dominus_self.
    apply dominus_self.

  (* Case LetUnit *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      (* question: nicer way to do this field deconstruction? *)
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl.

      discriminate.
      discriminate.

      {
        destruct (IHe1 G D Dl T Tl Typ.Unit He1TC) as [ IHe1D [IHe1T IHe1WT] ].
        destruct (IHe2 G Dl D' Tl T' t H) as [ IHe2D [IHe2T IHe2WT] ].
        split.
        apply (submap_trans D' Dl D); auto.
        split.
        apply (submap_trans T' Tl T); auto.
        {
          eapply WTLetUnit.
          eauto.
          eauto.
          apply submap_dominus; auto.
          apply submap_dominus; auto.
        }
      }

      discriminate.
      discriminate.
      discriminate.
    }
    discriminate.

  (* Case Pair *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.

    destruct (typecheck G D T e1) eqn:He1TC.
    {
      destruct (typecheck G (Df l) (Tf l) e2) eqn:He2TC.
      {
        inversion H; subst; simpl in *.
        destruct (IHe1 G D (Df l) T (Tf l) (tf l) He1TC) as [ IHe1D [IHe1T IHe1WT] ].
        destruct (IHe2 G (Df l) (Df l0) (Tf l) (Tf l0) (tf l0) He2TC) as [ IHe2D [IHe2T IHe2WT] ].
        
        split.
        apply (submap_trans (Df l0) (Df l) D); auto.
        split.
        apply (submap_trans (Tf l0) (Tf l) T); auto.
        
        eapply WTPair.
        eauto.
        eauto.
        apply submap_dominus; auto.
        apply submap_dominus; auto.
      }
      discriminate.
    }
    discriminate.

  (* Case LetPair *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      destruct (FSet.MF.eq_dec x y) eqn:Hxeqy.
      { discriminate. }
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl.

        discriminate.
        discriminate.
        discriminate.

        {
          destruct (Map.find x Dl) eqn:HxinDl.
          discriminate.
          destruct (Map.find y Dl) eqn:HyinDl.
          discriminate.
          destruct (typecheck
                      (Map.remove x (Map.remove y G))
                      (Map.add x t0_1 (Map.add y t0_2 Dl))
                      Tl e2) eqn: He2TC.
          destruct (Map.find x (Df l0)) eqn:HxinDl0.
          discriminate.
          destruct (Map.find y (Df l0)) eqn:HyinDl0.
          discriminate.

          inversion H; subst; simpl in *.
          
          destruct (IHe1 G D Dl T Tl (Tensor t0_1 t0_2) He1TC) as [ IHe1D [IHe1T IHe1WT] ].
          destruct (IHe2
                      (Map.remove x (Map.remove y G))
                      (Map.add x t0_1 (Map.add y t0_2 Dl))
                      D' Tl T' t He2TC
                   ) as [ IHe2D [IHe2T IHe2WT] ].

          pose proof (submap_add D' Dl y t0_2 (none_nmaps D' y HyinDl0)
                        (submap_add D' (Map.add y t0_2 Dl) x t0_1
                           (none_nmaps D' x HxinDl0) IHe2D)) as HD'submapDl.
          
          split.
          apply (submap_trans D' Dl D  HD'submapDl); auto. 
        
          split.
          apply (submap_trans T' Tl T); auto.

          eapply WTLetPair.
          eauto.

          {
            rewrite (dominus_add_comm
                       (Map.add y t0_2 Dl) D' x t0_1 (none_nmaps D' x HxinDl0)) in IHe2WT.
            rewrite (dominus_add_comm Dl D' y t0_2 (none_nmaps D' y HyinDl0)) in IHe2WT.
            eauto.
          }

          apply submap_dominus; auto.

          apply dominus_nin; auto.
          apply none_nmaps; auto.
          
          apply dominus_nin; auto.
          apply none_nmaps; auto.

          auto.
          
          apply submap_dominus; auto.

          discriminate.
        }
        discriminate.
        discriminate.
      }
    }
    destruct (FSet.MF.eq_dec x y).
    discriminate.
    discriminate.
    
  (* Case Meas *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.
    
    destruct (typecheck G D T e) eqn:HeTC.
    {
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl.

      discriminate.

      {
        inversion H; subst; simpl.

        destruct (IHe G D D' T T' QUBIT HeTC) as [ IHeD [IHeT IHeWT] ].

        split.
        auto.
        split.
        auto.
        eapply WTMeas; auto.
      }

      discriminate.
      discriminate.
      discriminate.
      discriminate.
    }
    
    discriminate.

    (* Case Qref *)
    + intros.
      unfold typecheck in H.

      destruct (Map.find q T) eqn:HqinT.
      inversion H; subst; simpl.

      split.
      apply submap_refl.
      split.
      apply submap_remove; auto.

      eapply WTQRef.
      apply dominus_self.
      apply dominus_singleton; auto.
      apply some_maps; eauto.

      discriminate.

    (* Case New *)
    + intros.
      unfold typecheck in H.
      fold typecheck in H.
      destruct (typecheck G D T e) eqn:HeTC.
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl.

        {
          inversion H; subst; simpl.

          destruct (IHe G D D' T T' BIT HeTC) as [ IHeD [IHeT IHeWT] ].

          split.
          auto.
          split.
          auto.

          apply WTNew.
          auto.
        }

        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
      }
      discriminate.

    (* Case Unitary *)
    + intros.
      unfold typecheck in H.
      fold typecheck in H.
      destruct (typecheck G D T e) eqn:HeTC.
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl.
        { discriminate. }

        destruct (type_of_unitary U) eqn:HU.
          
        discriminate.
        
        {
          inversion H; subst; simpl.
          destruct (IHe G D D' T T' QUBIT HeTC) as [ IHeD [IHeT IHeWT] ].
          split.
          auto.
          split.
          auto.
          
          eapply WTUnitary.
          auto.
          auto.
        }
        
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.

        destruct t0_1.
        discriminate.

        destruct t0_2.
        discriminate.

        destruct (type_of_unitary U) eqn:HU.
        discriminate.
        discriminate.
        discriminate.

        destruct t0_1.
        discriminate.

        destruct t0_2.
        discriminate.

        inversion H; subst; simpl.
        destruct (IHe G D D' T T' (Tensor QUBIT QUBIT) HeTC) as [ IHeD [IHeT IHeWT] ].

        split.
        auto.
        split.
        auto.

        eapply WTUnitary.
        auto.
        auto.

        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
        discriminate.
      }
      discriminate.

    (* Case Lambda *)
    + intros.
      unfold typecheck in H.
      fold typecheck in H.

      destruct (Map.find x D) eqn:HxinD.
      { discriminate. }
      {
        destruct (typecheck (Map.remove x G) (Map.add x t D) T e) eqn:HeTC.
        {
          destruct (Map.find x (Df l)) eqn:Hxinl.
          { discriminate. }
          {
            inversion H; subst; simpl.

            destruct (IHe
                        (Map.remove x G)
                        (Map.add x t D)
                        (Df l)
                        T
                        (Tf l)
                        (tf l)
                        HeTC
                     )  as [ IHeD [IHeT IHeWT] ].

            split.
            {
              apply (submap_add (Df l) D x t); auto.
              apply none_nmaps; auto.
            }
            split.
            { auto. }
            {
              eapply WTLambda.
              {
                apply dominus_nin; auto.
                apply none_nmaps; auto.
              }
              { 
                rewrite (dominus_add_comm D (Df l) x t (none_nmaps (Df l) x Hxinl)) in IHeWT.
                auto.
              }
            }
          }
        }
        discriminate.
      }
        
    (* Case Fix *)
    + intros.
      unfold typecheck in H.
      fold typecheck in H.

      destruct (FSet.MF.eq_dec f x) eqn:Hxeqy.
      { discriminate. }
      {
        destruct (typecheck (Map.add f (Lolli (BANG t1) t2) (Map.add x t1 G)) D T e) eqn:HeTC.
        {
          (* Note: somewhat nicer way to deconstruct boolean conjunctions
             than conversion to Prop as in Case Bang. *)
          destruct Map.domain_eqb eqn:HeqcheckD in H.
          {
            destruct Map.domain_eqb eqn:HeqcheckT in H.
            {
              destruct eqb eqn:Heqcheckt in H.
              {
                simpl in H.
                inversion H; subst; simpl.
                split.
                { apply submap_refl. }
                split. 
                { apply submap_refl. }
                {
                  destruct (IHe
                              (Map.add f (Lolli (BANG t1) t2) (Map.add x t1 G))
                              D' (Df l) T' (Tf l) (tf l) HeTC) as [ IHeD [IHeT IHeWT] ].

                  rewrite (submap_dom_eq (Df l) D' IHeD HeqcheckD) in *.
                  rewrite (submap_dom_eq (Tf l) T' IHeT HeqcheckT) in *.
                  rewrite (typ_eqb_eq (tf l) t2 Heqcheckt) in *.

                  eapply WTFix.
                  auto.
                  apply dominus_self.
                  apply dominus_self.
                  auto.
                }
              }
              simpl in H; discriminate.
            }
            simpl in H; discriminate.
          }
          simpl in H; discriminate.
        }
        discriminate.
      }
      
    (* Case App *)
    + intros.
      unfold typecheck in H.
      fold typecheck in H.

      destruct (typecheck G D T e1) eqn:He1TC.
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl.
        discriminate. 
        discriminate. 
        discriminate. 
        discriminate.
        {
          destruct (typecheck G Dl Tl e2) eqn:He2TC.
          {
            (* Note: this destruction oddly does not work if arguments are
               included, i.e.; as (eqb t0_1 (tf l0)). *)
            destruct eqb eqn:Hreteq.
            {              
              rewrite (typ_eqb_eq t0_1 (tf l0) Hreteq) in *.
              inversion H; subst; simpl.
              
              destruct (IHe1 G D Dl T Tl (Lolli (tf l0) t) He1TC) as [ IHe1D [IHe1T IHe1WT] ].
              destruct (IHe2 G Dl (Df l0) Tl (Tf l0) (tf l0) He2TC) as [ IHe2D [IHe2T IHe2WT] ].

              split.
              apply (submap_trans (Df l0) Dl D); auto.
              split.
              apply (submap_trans (Tf l0) Tl T); auto.

              eapply WTApp.
              eauto.
              eauto.
              apply submap_dominus; auto.
              apply submap_dominus; auto.
            }
            discriminate.
          }
          discriminate.
        }
        discriminate.
      }
      discriminate.
Qed.
