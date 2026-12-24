import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteChainCompletion.Chain

/-! Elementary one-link consequences of the ORIGINAL fixed chain metric.
These ordinary cost inequalities add no geometry or probabilistic premise. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.CompletionOriginBarrier
open Common VertexRoot
open WP.V5.Brownian.BC.Geometry

lemma chainEDistance_le_link (c : Code) (x y : RawPoint c) :
    chainEDistance c x y ≤ linkCost c x y := by
  classical
  let p : Fin (1+1) → RawPoint c := fun i => if i=0 then x else y
  unfold chainEDistance
  calc
    _ ≤ ⨅ q : Fin (1+1) → RawPoint c,
        if q 0=x ∧ q ⟨1,by omega⟩=y then
          ∑ i : Fin 1, linkCost c (q i.castSucc) (q i.succ) else ∞ := iInf_le _ 1
    _ ≤ if p 0=x ∧ p ⟨1,by omega⟩=y then
          ∑ i : Fin 1, linkCost c (p i.castSucc) (p i.succ) else ∞ := iInf_le _ p
    _ = linkCost c x y := by simp [p]

lemma linkCost_within_le (c : Code) (v : Vertex c) (z w : Triangle) :
    linkCost c (v,z) (v,w) ≤ edist z.val w.val := by
  classical
  unfold linkCost
  split_ifs <;> simp_all

lemma chainEDistance_within_le (c : Code) (v : Vertex c) (z w : Triangle) :
    chainEDistance c (v,z) (v,w) ≤ edist z.val w.val :=
  (chainEDistance_le_link c _ _).trans (linkCost_within_le c v z w)

lemma projection_dist (c : Code) (R : ChainMetricRegularity c) (x y : RawPoint c) :
    dist (glueProjection c R x) (glueProjection c R y)=chainDistance c x y := rfl

lemma piece_dist_le (c : Code) (R : ChainMetricRegularity c)
    (v : Vertex c) (z w : Triangle) :
    dist (pieceMap c R v z) (pieceMap c R v w) ≤ dist z.val w.val := by
  rw [show dist (pieceMap c R v z) (pieceMap c R v w)=
    (chainEDistance c (v,z) (v,w)).toReal from rfl]
  have h := ENNReal.toReal_mono (edist_ne_top z.val w.val) (chainEDistance_within_le c v z w)
  simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using h

lemma projection_eq_of_glue (c : Code) (R : ChainMetricRegularity c)
    (x y : RawPoint c) (h : GluePair c x y ∨ GluePair c y x) :
    glueProjection c R x=glueProjection c R y := by
  classical
  have he : chainEDistance c x y=0 :=
    le_antisymm ((chainEDistance_le_link c x y).trans_eq (by simp [linkCost,h])) bot_le
  apply dist_eq_zero.mp
  rw [projection_dist,chainDistance,he,ENNReal.toReal_zero]

lemma piece_lipschitz (c : Code) (R : ChainMetricRegularity c) (v : Vertex c) :
    LipschitzWith 1 (pieceMap c R v) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq] using piece_dist_le c R v z w

end WP.V5.Brownian.BC.CompletionOriginBarrier
