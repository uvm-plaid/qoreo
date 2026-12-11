From Stdlib Require Export FSets.FMapList FSets.FSetList FSets.FMapFacts OrderedType OrderedTypeEx.
From QuantumLib Require Export Matrix Pad Quantum.
From Qoreo Require Export Expr.Expr.
From Qoreo Require Export Expr.Typecheck.
Export Var.Map.Tactics.

Lemma partition_ident : forall {X} (m1 m2 : Var.Map.t X),
    Var.Map.Partition m1 m2 m1 -> Var.Map.Empty m2.
Proof.
Admitted.

Lemma partition_sing : forall {X} (m1 m2 : Var.Map.t X) x t,
    Var.Map.Partition m1 m2 (Var.Map.remove x m1) ->
    Var.Map.find x m1 = Some t ->
    Var.Map.Singleton x t m2.
Proof.
Admitted.

Lemma some_maps : forall {X} (m : Var.Map.t X) x t,
    Var.Map.find x m = Some t -> Var.Map.MapsTo x t m.
Proof.
Admitted.

Lemma none_nmaps : forall {X} (m : Var.Map.t X) x,
    Var.Map.find x m = None -> ~ Var.Map.In x m.
Proof.
Admitted.

Lemma soundness : forall G D D1 D2 T T1 T2 e t,
    Typecheck.typecheck G D T e =
      Some {| Df := D2; Tf := T2; tf := t |} ->
    Var.Map.Partition D D1 D2 ->
    Var.Map.Partition T T1 T2 ->
    Expr.WellTyped G D1 T1 e t
.
Proof.
  (* intros G D D1 D2 T T1 T2 e t.
     generalize dependent e.  *) (* needed for case analysis (?) *)
  intros.
  unfold typecheck in H.
  induction e.
  
  + destruct (Var.Map.find (elt:=Typ.t) t0 G) eqn:HinG.
    {
      inversion H; subst.
      eapply WTCVar.
      apply (partition_ident D2 D1 H0).      
      apply (partition_ident T2 T1 H1).
      apply some_maps; auto.
    }

    {
      destruct (Var.Map.find (elt:=Typ.t) t0 D) eqn:HinD.
      inversion H; subst.
      eapply WTQVar.
      apply none_nmaps; auto.
      apply (partition_sing D); auto.
      apply (partition_ident T2); auto.
      discriminate.
    }

  + fold typecheck in H.
    fold typecheck in IHe1.
    fold typecheck in IHe2.
    
    destruct (typecheck G D T e1) eqn:He1TC.
