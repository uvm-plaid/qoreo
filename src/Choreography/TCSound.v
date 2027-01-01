From Qoreo Require Export Choreography.Typecheck.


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
      
