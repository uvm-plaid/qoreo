From Qoreo.Base Require Import Var.
From Stdlib Require Export
  FSets.FMapList FSets.FSetList FSets.FMapFacts OrderedType OrderedTypeEx.
From QuantumLib Require Export Matrix Pad Quantum.
From Qoreo.Expr Require Expr BaseProofs.
From Qoreo Require Export Expr.Typecheck.
Export Var.Map.Tactics.
From Stdlib Require Import Morphisms Setoid.

Definition dominus {X} (m1 m2 : Var.Map.t X) :=
  (Var.Map.setminus (Var.Map.domain m2) m1).

Global Instance dominus_proper {X} :
  Proper (Var.Map.Equal ==> Var.Map.Equal ==> Var.Map.Equal) (@dominus X).
Proof.
  intros m1 m1' Hm1 m2 m2' Hm2.
  unfold dominus.
  rewrite Hm1, Hm2. reflexivity.
Qed.


(*Definition submap {X} (m1 m2 : Var.Map.t X) := Var.Map.Partition m2 (dominus m2 m1) m1.*)
Definition submap {X} (m1 m2 : Var.Map.t X) :=
  forall x v, Var.Map.MapsTo x v m1 ->
              Var.Map.MapsTo x v m2.

Lemma submap_trans : forall {X} (m1 m2 m3 : Var.Map.t X),
    submap m1 m2 -> submap m2 m3 -> submap m1 m3.
Proof.
  intros ? m1 m2 m3 H H';
    unfold submap in *.
  intros x v Hmapsto1.
  apply H'.
  apply H.
  auto.
Qed.


Lemma dominus_self : forall {X} (m : Var.Map.t X), Var.Map.Empty (dominus m m).
Proof.
  intros X m.
  unfold dominus.
  apply Map.Proofs.Empty_find.
  intros x.
  rewrite Map.FSetProofs.find_setminus.
  destruct (Map.FSetProofs.in_dec x (Map.domain m)) as [Hin|Hnot].
  - reflexivity.
  - destruct (Map.M.find x m) as [v|] eqn:Hfind.
    + exfalso. apply Hnot. apply Map.Proofs.domain_In.
      exists v. apply Map.M.find_2. exact Hfind.
    + reflexivity.
Qed.


Lemma submap_refl : forall {X} (m : Var.Map.t X), submap m m.
Proof.
  intros X m x v H; auto.
Qed.

Global Instance submap_proper {X} :
  Proper (Var.Map.Equal ==> Var.Map.Equal ==> iff) (@submap X).
Proof.
  intros m1 m1' H1 m2 m2' H2.
  unfold submap.
  split; intros H x v Hmapsto.
  * rewrite <- H2. apply H. rewrite H1. auto.
  * rewrite H2. apply H. rewrite <- H1. auto.
Qed.


Lemma dominus_singleton_rem : forall {X} (m : Var.Map.t X) x t,
    Var.Map.MapsTo x t m ->
    Var.Map.Singleton x t (dominus m (Var.Map.remove x m)).
Proof.
  intros X m x t Hmapsto.
  intros z.
  unfold dominus.
  autorewrite with var_db.
  destruct (Var.Map.FSetProofs.in_dec z (Map.domain (Map.remove x m)))
      as [Hin | Hin];
      rewrite Map.Proofs.domain_In in Hin.
  { Var.simplify. }
  Var.Map.Tactics.compare x z.
  {
    Var.solve.
  }
  {
      Var.simplify.
      destruct (Var.Map.find z m) eqn:Hfind; auto.
      exfalso.
      apply Hin.
      split; auto.
      Var.solve.
  }
Qed.

Lemma dominus_singleton_add : forall {X} (m : Var.Map.t X) x t,
    ~ Var.Map.In x m ->
    Var.Map.Singleton x t (dominus (Var.Map.add x t m) m).
Proof.
Admitted.

Lemma dominus_add_comm : forall {X} (m1 m2 : Var.Map.t X) x t,
    ~ Var.Map.In x m2 ->
    Var.Map.Equal (dominus (Var.Map.add x t m1) m2) (Var.Map.add x t (dominus m1 m2)). 
Proof.
  intros X m1 m2 x t Hin.
  unfold dominus.
  apply (proj2 (Map.Properties.F.Equal_mapsto_iff _ _)).
  intros y v.
  split; intro H.
  - apply
      (proj1 (Map.FSetProofs.setminus_mapsto_iff y v (Map.domain m2)
        (Map.add x t m1))) in H.
    destruct H as [Hnot Hmap].
    apply (proj1 (Map.Properties.F.add_mapsto_iff m1 x y t v)) in Hmap.
    apply
      (proj2
        (Map.Properties.F.add_mapsto_iff
          (Map.setminus (Map.domain m2) m1) x y t v)).
    destruct Hmap as [[Heq Hval] | [Hneq Hmap]].
    + left. split; assumption.
    + right. split; [exact Hneq|].
      apply
        (proj2 (Map.FSetProofs.setminus_mapsto_iff y v
          (Map.domain m2) m1)).
      split; assumption.
  - apply
      (proj1
        (Map.Properties.F.add_mapsto_iff
          (Map.setminus (Map.domain m2) m1) x y t v)) in H.
    destruct H as [[Heq Hval] | [Hneq Hmap]].
    + subst y. subst v.
      apply
        (proj2 (Map.FSetProofs.setminus_mapsto_iff x t
          (Map.domain m2) (Map.add x t m1))).
      split.
      * intro HIn. apply Hin.
        apply (proj1 (Map.Proofs.domain_In X x m2)). exact HIn.
      * apply Map.M.add_1. reflexivity.
    + apply
        (proj1 (Map.FSetProofs.setminus_mapsto_iff y v
          (Map.domain m2) m1)) in Hmap.
      destruct Hmap as [Hnot Hmap].
      apply
        (proj2 (Map.FSetProofs.setminus_mapsto_iff y v
          (Map.domain m2) (Map.add x t m1))).
      split; [exact Hnot|].
      apply Map.M.add_2; assumption.
Qed.


Lemma submap_remove : forall {X} (m : Var.Map.t X) x, submap (Var.Map.remove x m) m. 
Proof.
  intros X m x y v H.
  Var.simplify.
Qed.

Lemma submap_add : forall {X} (m1 m2 : Var.Map.t X) x t,
     ~ Var.Map.In x m1 -> submap m1 (Var.Map.add x t m2) -> submap m1 m2.
Proof.
  intros X m1 m2 x v Hin Hsub y v' Hy.
  (*
    x ∉ m1
    m1 ⊆ m2,x↦t
    WTS m1 ⊆ m2
  *)
  assert (Hy' : Var.Map.MapsTo y v' (Var.Map.add x v m2)).
  { apply Hsub; auto. }
  Var.simplify.
  destruct Hy' as [[? ?] | [? Hy']]; subst; auto.
  {
    (* contradiction *)
    exfalso.
    apply Hin.
    exists v'. auto.
  }
Qed.


Lemma dominus_nin : forall {X} (m1 m2 : Var.Map.t X) x,
    ~ Var.Map.In x m1 -> ~ Var.Map.In x (dominus m1 m2).
Proof.
  intros X m1 m2 x Hnot Hin.
  unfold dominus in Hin.
  destruct Hin as [v Hmap].
  apply
    (proj1 (Map.FSetProofs.setminus_mapsto_iff x v (Map.domain m2) m1))
    in Hmap.
  destruct Hmap as [_ Hmap].
  apply Hnot. exists v. exact Hmap.
Qed.

Lemma submap_dominus : forall {X} (m1 m2 m3 : Var.Map.t X),
    submap m1 m2 -> submap m2 m3 ->
    Var.Map.Partition (dominus m3 m1) (dominus m3 m2) (dominus m2 m1).
Proof.
  intros X m1 m2 m3 H12 H23.
  unfold submap in H12, H23.
  unfold dominus.
  unfold Map.Partition, Map.Properties.Partition.
  split.
  - apply (proj2 (Map.Properties.Disjoint_alt _ _)).
    intros y v3 v2 Hleft Hright.
    apply
      (proj1 (Map.FSetProofs.setminus_mapsto_iff y v3
        (Map.domain m2) m3)) in Hleft.
    apply
      (proj1 (Map.FSetProofs.setminus_mapsto_iff y v2
        (Map.domain m1) m2)) in Hright.
    destruct Hleft as [Hnot2 _].
    destruct Hright as [_ Hmap2].
    apply Hnot2.
    apply (proj2 (Map.Proofs.domain_In X y m2)).
    exists v2. exact Hmap2.
  - intros y v.
    split; intro H.
    + apply
        (proj1 (Map.FSetProofs.setminus_mapsto_iff y v
          (Map.domain m1) m3)) in H.
      destruct H as [Hnot1 Hmap3].
      destruct (Map.FSetProofs.in_dec y (Map.domain m2))
        as [Hin2|Hnot2].
      * right.
        apply
          (proj2 (Map.FSetProofs.setminus_mapsto_iff y v
            (Map.domain m1) m2)).
        split; [exact Hnot1|].
        apply (proj1 (Map.Proofs.domain_In X y m2)) in Hin2.
        destruct Hin2 as [v2 Hmap2].
        pose proof (H23 y v2 Hmap2) as Hmap3'.
        assert (v2 = v) by
          (eapply Map.Properties.F.MapsTo_fun; eauto).
        subst v2. exact Hmap2.
      * left.
        apply
          (proj2 (Map.FSetProofs.setminus_mapsto_iff y v
            (Map.domain m2) m3)).
        split; assumption.
    + destruct H as [Hleft|Hright].
      * apply
          (proj1 (Map.FSetProofs.setminus_mapsto_iff y v
            (Map.domain m2) m3)) in Hleft.
        destruct Hleft as [Hnot2 Hmap3].
        apply
          (proj2 (Map.FSetProofs.setminus_mapsto_iff y v
            (Map.domain m1) m3)).
        split.
        -- intro Hin1.
           apply Hnot2.
           apply (proj2 (Map.Proofs.domain_In X y m2)).
           apply (proj1 (Map.Proofs.domain_In X y m1)) in Hin1.
           destruct Hin1 as [v1 Hmap1].
           exists v1. apply H12. exact Hmap1.
        -- exact Hmap3.
      * apply
          (proj1 (Map.FSetProofs.setminus_mapsto_iff y v
            (Map.domain m1) m2)) in Hright.
        destruct Hright as [Hnot1 Hmap2].
        apply
          (proj2 (Map.FSetProofs.setminus_mapsto_iff y v
            (Map.domain m1) m3)).
        split; [exact Hnot1|].
        apply H23. exact Hmap2.
Qed.


Lemma InA_neq_transitivity : forall X x (v : X) ls z,
  x <> z ->
  (exists v0, InA (@Map.eq_key_elt _) (z,v0) ((x,v)::ls))
  <->
  (exists v0, InA (@Map.eq_key_elt _) (z,v0) ls).
Proof.
  intros.
  split; intros [v0 Hin].
  * inversion Hin; subst; clear Hin; auto.
    { inversion H1; simpl in *; subst; clear H1.
      contradiction.
    }
    {
      eexists. eauto.
    }
  * exists v0.
    apply InA_cons_tl.
    auto.
Qed.

Lemma submap_find : forall {X} (m1 m2 : Var.Map.t X) x v,
  submap m1 m2 ->
  Var.Map.find x m1 = Some v ->
  Var.Map.find x m2 = Some v.
Proof.
  intros X m1 m2 x v Hsub Hfind.
  assert (Hmapsto : Var.Map.MapsTo x v m1) by Var.solve.
  apply Hsub in Hmapsto.
  Var.solve.
Qed.

Lemma submap_find_contra : forall {X} (m1 m2 : Var.Map.t X) x,
  submap m1 m2 ->
  Var.Map.find x m2 = None ->
  Var.Map.find x m1 = None.
Proof.
  intros X m1 m2 x Hsub Hfind.
  destruct (Map.find x m1) as [v | ] eqn:Hfind'; auto.
  assert (Hmapsto : Var.Map.MapsTo x v m1) by Var.solve.
  apply Hsub in Hmapsto.
  Var.solve.
Qed.

Lemma domain_eqb_In_iff : forall X (m1 m2 : Var.Map.t X),
  Var.Map.domain_eqb m1 m2 = true ->
  forall z, Var.Map.In z m1 <-> Var.Map.In z m2.
Proof.
  intros X m1 m2.
  unfold Var.Map.domain_eqb.
  intros.
  repeat rewrite Var.Map.Properties.F.elements_in_iff.
  remember (Var.Map.elements m1) as ls1 eqn:Hls1.
  remember (Var.Map.elements m2) as ls2 eqn:Hls2.
  clear m1 m2 Hls1 Hls2.
  revert ls2 H z.
  induction ls1 as [ | [x1 v1] ls1']; intros ls2 H z.
  {
    destruct ls2; inversion H. reflexivity.
  }
  simpl in H.
  destruct ls2 as [ | [x2 v2] ls2']; try discriminate.
  Var.Map.Tactics.compare x1 x2; try discriminate.
  Var.Map.Tactics.compare z x1.
  {
    split; intros;
      eexists; econstructor; reflexivity.
  }
  repeat rewrite InA_neq_transitivity; auto.
Qed.

Lemma submap_dom_eq : forall {X} (m1 m2 : Var.Map.t X),
    submap m1 m2 -> Var.Map.domain_eqb m1 m2 = true -> Var.Map.Equal m1 m2.
Proof.
  intros ? ? ? Hsub Hdom.
  unfold submap in Hsub.
  intros z.
  destruct (Var.Map.find z m1) as [v1 | ] eqn:Hfind1.
  { (* Thus z ↦ v1 ∈ m1 *)
    eapply submap_find in Hfind1; eauto.
  }
  destruct (Var.Map.find z m2) as [v2 | ] eqn:Hfind2; auto.
  { (* contradiction  to domain_eqb *)
    assert (Hin : Var.Map.In z m2) by Var.solve.
    rewrite <- domain_eqb_In_iff with (m1 := m1) in Hin; auto.
    Var.solve.
  }
Qed.

Lemma submap_both_dom_eq : forall {X} (m1 m2 m3: Var.Map.t X),
    submap m1 m3 -> submap m2 m3 -> Var.Map.domain_eqb m1 m2 = true -> Var.Map.Equal m1 m2.
Proof.
  intros ? m1 m2 m3 H1 H2 Hdom.
  intros z.
  destruct (Var.Map.find z m1) as [v1 | ] eqn:Hfind1.
  2:{ (* z ∉ m1 *)
    assert (Hin : ~ Var.Map.In z m1) by Var.solve. 
    erewrite domain_eqb_In_iff in Hin; eauto.
    Var.solve.
  }
  destruct (Var.Map.find z m2) as [v2 | ] eqn:Hfind2.
  2:{ (* z ∉ m2 *)
    assert (Hin : Var.Map.In z m1) by Var.solve.
    erewrite domain_eqb_In_iff in Hin; eauto.
    (* contradiction *)
    Var.solve.
  }
  { (* now want to show v1 = v2 *)
    assert (Hmapsto1 : Var.Map.MapsTo z v1 m1) by Var.solve.
    apply H1 in Hmapsto1.
    assert (Hmapsto2 : Var.Map.MapsTo z v2 m2) by Var.solve.
    apply H2 in Hmapsto2.
    Var.solve.
  }
Qed.

Lemma some_maps : forall {X} (m : Var.Map.t X) x t,
    Var.Map.find x m = Some t -> Var.Map.MapsTo x t m.
Proof.
  intros X m x t Hfind.
  apply Var.Map.find_2.
  exact Hfind.
Qed.

Lemma none_nmaps : forall {X} (m : Var.Map.t X) x,
    Var.Map.find x m = None -> ~ Var.Map.In x m.
Proof.
  intros X m x Hfind [e Hmaps].
  apply Var.Map.find_1 in Hmaps.
  rewrite Hfind in Hmaps.
  discriminate.
Qed.

(* reflection lemma is needed for type equality, see, e.g., the If, Fix, App cases. *)
Lemma typ_eqb_eq : forall t1 t2,
    Expr.Typ.eqb t1 t2 = true -> t1 = t2. (* typ_eq t1 t2. *)
Proof.
  intros.
  dependent induction t1; try discriminate; try reflexivity.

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

Lemma soundness_extends : forall p G D t G' D',
  Pattern.typecheck G D p t = Some (G',D') ->
  Pattern.Extends G D p t G' D'.
Proof.
  intros p.
  induction p as [ x | x y | ? | ? ].

  + intros.
    simpl in H.
    destruct (Map.find) eqn:HxinD; try discriminate.

    eapply Pattern.Extend.
    eapply Pattern.WTVar.
    instantiate (1 := Map.empty Typ.t).
    apply Map.empty_1.
    assert (Map.Singleton x t (dominus (Map.add x t D) D)).
    {
      apply dominus_singleton_add.
      apply none_nmaps; auto.
    }
    exact H0.
    (* FLAG: admitting tedious environment manipulation for now. *)
    admit.
    admit.

  + intros.
    simpl in H.
    destruct t eqn:Ht; try discriminate.
    destruct Map.find eqn:HxinD; try discriminate.

    eapply Pattern.Extend.
    

    
    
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
    simpl in H.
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
    simpl in H.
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
          rewrite (submap_dom_eq (Df l) D' IHeD HdomeqD) in IHeWT. 
          rewrite (submap_dom_eq (Tf l) T' IHeT HdomeqT) in IHeWT. 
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
    simpl in H.
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      (* question: nicer way to do this field deconstruction? *)
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl; try discriminate.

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
    simpl in H.
    
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl; try discriminate.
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

              rewrite <- (submap_both_dom_eq D' (Df l1) Dl IHe2D IHe3D HDdom) in *. 
              rewrite <- (submap_both_dom_eq T' (Tf l1) Tl IHe2T IHe3T HTdom) in *.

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
    simpl in H.
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      (* question: nicer way to do this field deconstruction? *)
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl; try discriminate.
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
    }
    discriminate.

  (* Case Pair *)
  + intros.
    simpl in H.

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
    simpl in H.
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      destruct (FSet.MF.eq_dec x y) eqn:Hxeqy.
      { discriminate. }
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl; try discriminate.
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
      }
    }
    destruct (FSet.MF.eq_dec x y); try discriminate.
    
  (* Case Meas *)
  + intros.
    simpl in H.
    
    destruct (typecheck G D T e) eqn:HeTC.
    {
      destruct l as [Dl Tl tl] eqn:Hl.
      destruct tl eqn:Htl; try discriminate.
      {
        inversion H; subst; simpl.

        destruct (IHe G D D' T T' QUBIT HeTC) as [ IHeD [IHeT IHeWT] ].

        split.
        auto.
        split.
        auto.
        eapply WTMeas; auto.
      }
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
      simpl in H.
      destruct (typecheck G D T e) eqn:HeTC.
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl; try discriminate.        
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
      }
      discriminate.

    (* Case Unitary *)
    + intros.
      simpl in H.
      destruct (typecheck G D T e) eqn:HeTC.
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl; try discriminate.
        destruct (type_of_unitary U) eqn:HU; try discriminate.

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

        destruct t0_1; try discriminate.

        destruct t0_2; try discriminate.

        destruct (type_of_unitary U) eqn:HU; try discriminate.

        destruct t0_1; try discriminate.

        destruct t0_2; try discriminate.

        inversion H; subst; simpl.
        destruct (IHe G D D' T T' (Tensor QUBIT QUBIT) HeTC) as [ IHeD [IHeT IHeWT] ].

        split.
        auto.
        split.
        auto.

        eapply WTUnitary.
        auto.
        auto.
      }
      discriminate.

    (* Case Lambda *)
    + intros.
      simpl in H.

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
      simpl in H.
      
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
      simpl in H.

      destruct (typecheck G D T e1) eqn:He1TC.
      {
        destruct l as [Dl Tl tl] eqn:Hl.
        destruct tl eqn:Htl; try discriminate.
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
      }
      discriminate.
Qed.
