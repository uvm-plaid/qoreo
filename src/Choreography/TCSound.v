From Qoreo Require Export Choreography.Typecheck.

(* FLAG: are these imported some other way? *)
Module VFacts := FSetFacts.Facts Var.FSet.
Module AFacts := FSetFacts.Facts Actor.FSet.
Module VMFacts := FMapFacts.Facts Var.Map.
Module AMFacts := FMapFacts.Facts Actor.Map.
Module VProps := FSetProperties.Properties Var.FSet.


Lemma soundness_pattern_tc : forall p G D t,
    Pattern.typecheck p t = Some (G, D) -> Pattern.WellTyped G D p t.
Proof.
  intros p.
  induction p as [ A p' | ? | ? ].

  + intros.
    simpl Pattern.typecheck in H.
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
 
      assert (Var.Map.Equal (ChorEnv.find A0 (Actor.Map.add A G1 ChorEnv.empty)) (Var.Map.empty _)).
      {
        assert (~ Actor.eq A A0).
        {
          intros Hcontra.
          rewrite <- AFacts.singleton_iff in Hcontra.
          contradiction.
        }
        assert (ChorEnv.Equal (Actor.Map.add A G1 ChorEnv.empty) (Actor.Map.singleton A G1)).
        {
          unfold Actor.Map.singleton.
          reflexivity.
        }
        rewrite H2.
        pose proof (ChorEnv.find_singleton' G1 A0 A) as Hfs.
        destruct (Actor.eq_dec A0 A) in Hfs.
        rewrite e0 in H1.
        assert (Actor.eq A A).
        reflexivity.
        contradiction.
        auto.
      }
      rewrite H1.
      apply Var.Map.empty_1.
    }
