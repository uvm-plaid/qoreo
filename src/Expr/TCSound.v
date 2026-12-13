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

Lemma submap_self : forall {X} (m : Var.Map.t X), submap m m.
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

Lemma some_maps : forall {X} (m : Var.Map.t X) x t,
    Var.Map.find x m = Some t -> Var.Map.MapsTo x t m.
Proof.
  intros.
Admitted.

Lemma none_nmaps : forall {X} (m : Var.Map.t X) x,
    Var.Map.find x m = None -> ~ Var.Map.In x m.
Proof.
Admitted.

Lemma soundness : forall e G D D' T T' t,
    typecheck G D T e = Some {| Df := D'; Tf := T'; tf := t |} ->
    submap D' D /\
      submap T' T /\
      WellTyped G (dominus D D') (dominus T T') e t
.
Proof.
  intros e.
  induction e as [ x | x | ? | x | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? ].

  (* Case Var *)
  + intros.
    unfold typecheck in H.
    destruct (Var.Map.find (elt:=Typ.t) x G) eqn:HinG.
    {
      inversion H; subst.
      split.
      { apply submap_self. }
      split.
      { apply submap_self. }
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
        { apply submap_self. }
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
        apply submap_self; auto.
      }
      split.
      {
        apply submap_self; auto.        
      }
      {
        eapply WTBang.
        destruct (IHe G D' (Df l) T' (Tf l) (tf l) HeTC)  as [ IHeD [IHeT IHeWT] ].
        {
          rewrite (submap_dom_eq (Df l) D' IHeD HdomeqD) in IHeWT. (* question: see submap_dom_eq *)
          rewrite (submap_dom_eq (Tf l) T' IHeT HdomeqT) in IHeWT. (* question: see submap_dom_eq *)
          auto.
        }
        { apply dominus_self; auto. }
        { apply dominus_self; auto. }
      }
      { discriminate. }
    }
    { discriminate. }

  (* Case LetBang *)
  + intros.
    unfold typecheck in H.
    fold typecheck in H.
          
(*
Lemma tc_partition : forall e G D D' T T' t,
    Typecheck.typecheck G D T e = Some {| Df := D'; Tf := T'; tf := t |} ->
    Var.Map.Partition D D' (dominus D D') /\ Var.Map.Partition T T' (dominus T T').
Proof.
Admitted.

Lemma soundness : forall e G D D' T T' t,
    Typecheck.typecheck G D T e = Some {| Df := D'; Tf := T'; tf := t |} ->
    Expr.WellTyped G (dominus D D') (dominus T T') e t
.
Proof.
  intros e.
  induction e as [ x | x | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? ].
  
  + intros.
    unfold typecheck in H.
    destruct (Var.Map.find (elt:=Typ.t) x G) eqn:HinG.
    {
      inversion H; subst.
      eapply WTCVar.
      apply dominus_self.
      apply dominus_self.
      apply some_maps; auto.
    }

    {
      destruct (Var.Map.find (elt:=Typ.t) x D) eqn:HinD.
      inversion H; subst.
      eapply WTQVar.
      apply none_nmaps; auto.
      apply dominus_singleton; apply some_maps; auto.
      apply dominus_self.
      discriminate.
    }

  + intros.
    unfold typecheck in H.
    fold typecheck in H. (* nicer way to do this? *)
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
          
          eapply WTLetIn.
          {
            specialize (IHe1 G D (Df l) T (Tf l) (tf l) He1TC).
            eapply IHe1.
          }
          {
            specialize (IHe2
                          (Var.Map.remove x G)
                          (Var.Map.add x (tf l) (Df l))
                          (Df l0)
                          (Tf l)
                          (Tf l0)
                          (tf l0)
                          He2TC
                       ).
            {
              pose proof (none_nmaps (Df l0) x Hxinl0) as Hnmaps.
              pose proof (dominus_add (Df l) (Df l0) x (tf l) Hnmaps) as Hmma.
              rewrite Hmma in IHe2.
              inversion H; subst.              
              eapply IHe2.
            }
          }
          {
            pose proof (tc_partition e1 G D (Df l) T (Tf l) (tf l) He1TC) as He1TCpart. 
            pose proof (tc_partition e2
                          (Var.Map.remove (elt:=Typ.t) x G)
                          (Var.Map.add x (tf l) (Df l))
                          (Df l0)
                          (Tf l)
                          (Tf l0)
                          (tf l0)
                          He2TC
              ) as He2TCpart. 
            inversion H; subst; simpl; simpl in He2TCpart.
            destruct He1TCpart as [ He1TCpartD He1TCpartT ].
            destruct He2TCpart as [ He2TCpartD He2TCpartT ].
*)
            
(* 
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

Lemma soundness' : forall e G D D1 D2 T T1 T2 t,
    Typecheck.typecheck G D T e =
      Some {| Df := D2; Tf := T2; tf := t |} ->
    Var.Map.Partition D D1 D2 ->
    Var.Map.Partition T T1 T2 ->
    Expr.WellTyped G D1 T1 e t
.
Proof.
  intros e.
  induction e as [ x | x | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? | ? ].
  
  + intros.
    unfold typecheck in H.
    destruct (Var.Map.find (elt:=Typ.t) x G) eqn:HinG.
    {
      inversion H; subst.
      eapply WTCVar.
      apply (partition_ident D2 D1 H0).      
      apply (partition_ident T2 T1 H1).
      apply some_maps; auto.
    }

    {
      destruct (Var.Map.find (elt:=Typ.t) x D) eqn:HinD.
      inversion H; subst.
      eapply WTQVar.
      apply none_nmaps; auto.
      apply (partition_sing D); auto.
      apply (partition_ident T2); auto.
      discriminate.
    }

  + intros.
    unfold typecheck in H.
    fold typecheck in H. (* nicer way to do this? *)
    destruct (typecheck G D T e1) eqn:He1TC.
    {
      destruct Var.Map.find in H.
      {
        discriminate.
      }
      {
        eapply WTLetIn.
        specialize (IHe1 G D D1 (Df l) T T1 (Tf l) (tf l)).

        (* 
        instantiate (5 := D).
        instantiate (4 := T).
        *)
*)
