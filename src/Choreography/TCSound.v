From Qoreo Require Export Choreography.Typecheck.
From Qoreo Require Choreography.Lemmas. 
From Qoreo Require Expr.TCSound. 

(* FLAG: are these imported some other way? *)
Module VFacts := FSetFacts.Facts Var.FSet.
Module AFacts := FSetFacts.Facts Actor.FSet.
Module VMFacts := FMapFacts.Facts Var.Map.
Module AMFacts := FMapFacts.Facts Actor.Map.
Module VProps := FSetProperties.Properties Var.FSet.

Definition subenv {T} (CE1 CE2 : ChorEnv.t T) :=
  forall A, Expr.TCSound.submap (ChorEnv.find A CE1) (ChorEnv.find A CE2).

Lemma subenv_refl : forall {T} (CE : ChorEnv.t T), subenv CE CE.
Proof.
Admitted.

Lemma subenv_trans : forall {T} (CE1 CE2 CE3 : ChorEnv.t T),
    subenv CE1 CE2 -> subenv CE2 CE3 -> subenv CE1 CE3.
Proof.
Admitted.

Lemma subenv_dominus : forall  {T} (CE1 CE2 CE3 : ChorEnv.t T),
    subenv CE1 CE2 -> subenv CE2 CE3 ->
    ChorEnv.Partition (ChorEnv.dominus CE3 CE1)
      (ChorEnv.dominus CE3 CE2) (ChorEnv.dominus CE2 CE1).
Proof.
Admitted.

Lemma subenv_add : forall {T} A (CE : ChorEnv.t T) (m : Var.Map.t T),
    Expr.TCSound.submap m (ChorEnv.find A CE) ->
    subenv (Actor.Map.add A m CE) CE.
Proof.
Admitted.

Lemma dominus_mapdominus : forall {T} A (CE : ChorEnv.t T) (m : Var.Map.t T),
    ChorEnv.Equal
      (ChorEnv.dominus CE (Actor.Map.add A m CE)) 
      (Actor.Map.add A (TCSound.dominus (ChorEnv.find A CE) m) CE).
Proof.
Admitted.

Lemma dominus_self : forall {T} (CE : ChorEnv.t T),
    ChorEnv.Empty (ChorEnv.dominus CE CE).
Proof.
Admitted.

Lemma dominus_empex_singleton : forall {T} A (CE : ChorEnv.t T) (m : Var.Map.t T),
    ChorEnv.EmptyExcept (Actor.FSet.singleton A) (ChorEnv.dominus CE (Actor.Map.add A m CE)).
Proof.
Admitted.

Lemma concat_partition : forall {T} (CE1 CE2 : ChorEnv.t T),
    ChorEnv.Disjoint CE1 CE2 ->
    ChorEnv.Partition (ChorEnv.concat CE1 CE2) CE1 CE2.
Proof.
  intros.
  unfold ChorEnv.concat.
Admitted.

Lemma soundness_pattern_tc : forall p G D t,
    Pattern.typecheck p t = Some (G, D) ->
    Pattern.WellTyped G D p t.
Proof.
  intros p.
  induction p as [ A p' | ? | ? ].

  + intros.
    simpl Typecheck.Pattern.typecheck in H.
    destruct t as [ A' | ? | ? ] eqn:Ht0; try discriminate.
    destruct (Actor.eq_dec A A'); subst; try discriminate.
    destruct (Expr.Typecheck.Pattern.typecheck p' t0) eqn:HpTC; try discriminate.
    destruct p as [ G1 D1 ].
    rewrite <- e in *.
    inversion H; subst; simpl.
    eapply Choreography.Pattern.WTLoc.
    {
      unfold ChorEnv.EmptyExcept.
      intros.
 
      assert (Var.Map.Equal (ChorEnv.find A0 (Actor.Map.add A G1 ChorEnv.empty)) (Var.Map.empty _)) as HVMeq.
      {
        assert (~ Actor.eq A A0) as HAneq.
        {
          intros Hcontra.
          rewrite <- AFacts.singleton_iff in Hcontra.
          contradiction.
        }
        assert (ChorEnv.Equal (Actor.Map.add A G1 ChorEnv.empty) (Actor.Map.singleton A G1)) as HCEeq.
        {
          unfold Actor.Map.singleton.
          reflexivity.
        }
        rewrite HCEeq.
        pose proof (ChorEnv.find_singleton' G1 A0 A) as Hfs.
        destruct (Actor.eq_dec A0 A) in Hfs.
        rewrite e0 in HAneq.
        assert (Actor.eq A A).
        reflexivity.
        contradiction.
        auto.
      }
      rewrite HVMeq.
      apply Var.Map.empty_1.
    }
    {
      unfold ChorEnv.EmptyExcept.
      intros.
 
      assert (Var.Map.Equal (ChorEnv.find A0 (Actor.Map.add A D1 ChorEnv.empty)) (Var.Map.empty _)) as HVMeq.
      {
        assert (~ Actor.eq A A0) as HAneq.
        {
          intros Hcontra.
          rewrite <- AFacts.singleton_iff in Hcontra.
          contradiction.
        }
        assert (ChorEnv.Equal (Actor.Map.add A D1 ChorEnv.empty) (Actor.Map.singleton A D1)) as HCEeq.
        {
          unfold Actor.Map.singleton.
          reflexivity.
        }
        rewrite HCEeq.
        pose proof (ChorEnv.find_singleton' D1 A0 A) as Hfs.
        destruct (Actor.eq_dec A0 A) in Hfs.
        rewrite e0 in HAneq.
        assert (Actor.eq A A).
        reflexivity.
        contradiction.
        auto.
      }
      rewrite HVMeq.
      apply Var.Map.empty_1.
    }
    {
      assert (Actor.eq A A).
      reflexivity.
      pose proof (ChorEnv.find_add' A A G1 ChorEnv.empty) as HfaG.
      destruct (Actor.eq_dec A A) in HfaG.
      rewrite HfaG.
      pose proof (ChorEnv.find_add' A A D1 ChorEnv.empty) as HfaD.
      destruct (Actor.eq_dec A A) in HfaD.
      rewrite HfaD.
      apply TCSound.soundness_pattern_tc; auto.
      contradiction.
      contradiction.
    }
  
  + intros.
    simpl Pattern.typecheck in H.
    destruct t; try discriminate.
    inversion H; subst; simpl.
    eapply Pattern.WTUnit.
    eapply ChorEnv.empty_Empty.
    unfold ChorEnv.empty.
    reflexivity.
    eapply ChorEnv.empty_Empty.
    unfold ChorEnv.empty.
    reflexivity.

  + intros.
    simpl Pattern.typecheck in H.
    destruct t eqn:Ht in H; try discriminate.
    destruct Pattern.typecheck eqn:HTCp1 in H; try discriminate.
    destruct p as [ G1 D1 ] in HTCp1, H.
    destruct Pattern.typecheck eqn:HTCp2 in H; try discriminate.
    destruct p as [ G2 D2 ] in HTCp2, H.
    destruct (ChorEnv.disjoint G1 G2 && ChorEnv.disjoint D1 D2) eqn:Hchk in H; try discriminate.
    inversion H; subst; simpl.
    specialize (IHp1 G1 D1 t0_1 HTCp1).
    specialize (IHp2 G2 D2 t0_2 HTCp2).
    apply Bool.andb_true_iff in Hchk as [ HchkG HchkD ].
    pose proof (ChorEnv.disjoint_1 G1 G2 HchkG) as HdjG. 
    pose proof (ChorEnv.disjoint_1 D1 D2 HchkD) as HdjD. 
    
    eapply Pattern.WTPair; eauto.
    apply concat_partition; auto.
    apply concat_partition; auto.
Qed.
    
Lemma soundness_pattern_extends : forall D' G D p t G0 D0 G1 D1,
    Pattern.typecheck p t = Some (G0, D0) -> 
    Pattern.extends G0 D0 G D = Some (G1,D1) ->
    subenv D' D1 ->
    ChorEnv.Disjoint D' D0 ->
    subenv D' D /\
      Pattern.Extends G (ChorEnv.dominus D D') p t G1 (ChorEnv.dominus D1 D').
Proof.
Admitted.

Lemma soundness : forall C G D D' T T' t,
    typecheck G D T C = Some {| Df := D'; Tf := T'; tf := t |} ->
    subenv D' D /\
      subenv T' T /\
      WellTyped G (ChorEnv.dominus D D') (ChorEnv.dominus T T') C t.
Proof.
  intros C.
  induction C as [ p | A e | ? | ? | A e B | A B | A e ].

  (* Case LetIn *)
  +  intros G D D' T T' t HTCLetIn.
     simpl typecheck in HTCLetIn.
     destruct typecheck eqn:HTCC1; try discriminate.
     destruct l eqn:HC1l; try discriminate.
     destruct Pattern.typecheck eqn:HpTC; try discriminate.
     destruct p0 as [ G0 D0 ].
     destruct Pattern.extends eqn:Hpex; try discriminate.
     destruct p0 as [ G'' D'' ].
     destruct typecheck eqn:HTCC2 in HTCLetIn; try discriminate.
     destruct ChorEnv.disjoint eqn:Hdj; try discriminate.
     inversion l0; subst; simpl.
     rewrite HTCLetIn in HTCC2.
     destruct (IHC1 G D Df T Tf tf HTCC1) as [ IHC1D [IHC1T IHC1WT] ]. 
     destruct (IHC2 G'' D'' D' Tf T' t HTCC2) as [ IHC2D [IHC2T IHC2WT] ].
     injection HTCLetIn as Hl0; intros.
     rewrite Hl0 in Hdj; simpl in Hdj.
     destruct (soundness_pattern_extends
                   D' G Df p tf G0 D0 G'' D'' HpTC Hpex IHC2D 
                     (ChorEnv.disjoint_1 D' D0 Hdj)) as [ Hdj' HpEx ].
     pose proof (subenv_trans D' Df D Hdj' IHC1D).
     pose proof (subenv_trans T' Tf T IHC2T IHC1T).
     
     split; auto; split; auto.
     eapply WTLetIn; eauto.
     apply subenv_dominus; auto.
     apply subenv_dominus; auto.

  (* Case Local *)
  +  intros G D D' T T' t HTCLoc.
     simpl typecheck in HTCLoc.
     destruct Expr.Typecheck.typecheck eqn:HTCe; try discriminate.
     inversion HTCLoc; subst; simpl.
     destruct l eqn:Hl in HTCe; subst; simpl.
     destruct (Expr.TCSound.soundness
                   e
                   (ChorEnv.find A G)
                   (ChorEnv.find A D)
                   Df
                   (ChorEnv.find A T)
                   Tf
                   tf
                   HTCe) as [ HsmD [ HsmT HWTe ] ].
     pose proof (subenv_add A D Df HsmD).
     pose proof (subenv_add A T Tf HsmT).

     split; auto; split; auto.
     eapply WTLoc; eauto.
     {
       rewrite (dominus_mapdominus A D Df).
       rewrite (ChorEnv.find_add' A A (TCSound.dominus (ChorEnv.find A D) Df) D).
       destruct (Actor.eq_dec A A).
       rewrite (dominus_mapdominus A T Tf).
       rewrite (ChorEnv.find_add' A A (TCSound.dominus (ChorEnv.find A T) Tf) T).
       destruct (Actor.eq_dec A A).
       auto.
       contradiction.
       exfalso.
       destruct n.
       reflexivity.
     }
     apply dominus_empex_singleton; auto.
     apply dominus_empex_singleton; auto.

  (* Case Unit *)
  + intros G D D' T T' t HTCUnit.
    simpl typecheck in HTCUnit.
    inversion HTCUnit; subst; simpl.

    split.
    apply subenv_refl.
    split.
    apply subenv_refl.
    eapply WTUnit; apply dominus_self.

  (* Case Pair *)
  + intros G D D' T T' t HTCPair.
    simpl typecheck in HTCPair.
    destruct typecheck eqn:HTCC1; try discriminate.
    destruct l eqn:HC1l; try discriminate.
    destruct typecheck eqn:HTCC2 in HTCPair; try discriminate.
    destruct l0 eqn:HC1l0; try discriminate.
    inversion HTCPair; subst; simpl.
    destruct (IHC1 G D Df T Tf tf HTCC1) as [ IHC1D [IHC1T IHC1WT] ]. 
    destruct (IHC2 G Df D' Tf T' tf0 HTCC2) as [ IHC2D [IHC2T IHC2WT] ].
    pose proof (subenv_trans D' Df D IHC2D IHC1D).
    pose proof (subenv_trans T' Tf T IHC2T IHC1T).

    split; auto.
    split; auto.
    eapply WTPair; eauto; apply subenv_dominus; auto.
    
  (* Case Send *)
  + intros G D D' T T' t HTCSend.
    simpl typecheck in HTCSend.
    destruct Expr.Typecheck.typecheck eqn:HTCe; try discriminate.
    destruct l eqn:Hl in HTCSend; subst; simpl.
    destruct tf eqn:Htf in HTCSend; subst; simpl; try discriminate.
    inversion HTCSend; subst; simpl.
    destruct (Expr.TCSound.soundness
                e
                (ChorEnv.find A G)
                (ChorEnv.find A D)
                Df
                (ChorEnv.find A T)
                Tf
                (BANG t0)
                HTCe) as [ HsmD [ HsmT HWTe ] ].

    split.
    apply subenv_add; auto.
    split.
    apply subenv_add; auto.
    eapply WTSend; eauto.
    {
      rewrite (dominus_mapdominus A D Df).
      rewrite (ChorEnv.find_add' A A (TCSound.dominus (ChorEnv.find A D) Df) D).
      destruct (Actor.eq_dec A A).
      rewrite (dominus_mapdominus A T Tf).
      rewrite (ChorEnv.find_add' A A (TCSound.dominus (ChorEnv.find A T) Tf) T).
      destruct (Actor.eq_dec A A).
      auto.
      contradiction.
      exfalso.
      destruct n.
      reflexivity.
    }
    apply dominus_empex_singleton; auto.
    apply dominus_empex_singleton; auto.

  (* Case EPR *)
  + intros G D D' T T' t HTCEPR.
    simpl typecheck in HTCEPR.
    inversion HTCEPR; subst; simpl.

    split.
    apply subenv_refl.
    split.
    apply subenv_refl.
    eapply WTEPR; eauto; apply dominus_self.

    
  (* Case If *)
  + intros G D D' T T' t HTCIf.
    simpl typecheck in HTCIf.
    
