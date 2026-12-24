import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.GraftedComplex

/-! Actual finite chains in the literal grafted triangle metric. No black
stub or child's artificial incoming leaf is added to the physical carrier. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot
open WP.V5.Brownian.BC.Geometry

lemma chainEDistance_le_link (g : GraftedData) (x y : GraftRawPoint g) :
    graftedChainEDistance g x y ≤ graftedLinkCost g x y := by
  classical
  let p : Fin (1+1) → GraftRawPoint g := fun i => if i=0 then x else y
  unfold graftedChainEDistance
  calc
    _ ≤ ⨅ q : Fin (1+1) → GraftRawPoint g,
        if q 0=x ∧ q ⟨1,by omega⟩=y then
          ∑ i : Fin 1, graftedLinkCost g (q i.castSucc) (q i.succ) else ∞ := iInf_le _ 1
    _ ≤ if p 0=x ∧ p ⟨1,by omega⟩=y then
          ∑ i : Fin 1, graftedLinkCost g (p i.castSucc) (p i.succ) else ∞ := iInf_le _ p
    _ = graftedLinkCost g x y := by simp [p]

lemma linkCost_within_le (g : GraftedData) (v : GraftVertex g) (z w : Triangle) :
    graftedLinkCost g (v,z) (v,w) ≤ edist z.val w.val := by
  classical
  unfold graftedLinkCost
  split_ifs <;> simp_all

lemma chainEDistance_within_le (g : GraftedData) (v : GraftVertex g) (z w : Triangle) :
    graftedChainEDistance g (v,z) (v,w) ≤ edist z.val w.val :=
  (chainEDistance_le_link g _ _).trans (linkCost_within_le g v z w)

lemma projection_dist (g : GraftedData) (R : GraftMetricRegularity g) (x y : GraftRawPoint g) :
    dist (graftProjection g R x) (graftProjection g R y)=graftedChainDistance g x y := rfl

lemma piece_dist_le (g : GraftedData) (R : GraftMetricRegularity g)
    (v : GraftVertex g) (z w : Triangle) :
    dist (graftPiece g R v z) (graftPiece g R v w) ≤ dist z.val w.val := by
  rw [show dist (graftPiece g R v z) (graftPiece g R v w)=
    (graftedChainEDistance g (v,z) (v,w)).toReal from rfl]
  have h := ENNReal.toReal_mono (edist_ne_top z.val w.val) (chainEDistance_within_le g v z w)
  simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using h

lemma projection_eq_of_glue (g : GraftedData) (R : GraftMetricRegularity g)
    (x y : GraftRawPoint g) (h : graftedGluePair g x y ∨ graftedGluePair g y x) :
    graftProjection g R x=graftProjection g R y := by
  classical
  have he : graftedChainEDistance g x y=0 :=
    le_antisymm ((chainEDistance_le_link g x y).trans_eq (by simp [graftedLinkCost,h])) bot_le
  apply dist_eq_zero.mp
  rw [projection_dist,graftedChainDistance,he,ENNReal.toReal_zero]

lemma piece_lipschitz (g : GraftedData) (R : GraftMetricRegularity g) (v : GraftVertex g) :
    LipschitzWith 1 (graftPiece g R v) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq] using piece_dist_le g R v z w

end WP.V5.Brownian.BC.DecorationPath
