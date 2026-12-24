import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonBall.Isometry

/-! Actual piece maps into the fixed full chain quotient are 1-Lipschitz,
hence Borel. This proves the maps used by the literal triangle-area sum;
it is not an across-seed measurable selection assertion. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftCommonArea
open Common VertexRoot DecorationPath
open WP.V5.Brownian.BC.Geometry

lemma actual_graftPiece_dist_le (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) (x y : Triangle) :
    dist (graftPiece g G v x) (graftPiece g G v y)≤dist x y := by
  classical
  have hlink : graftedLinkCost g (v,x) (v,y)≤ENNReal.ofReal (dist x y) := by
    rw [←edist_dist]
    unfold graftedLinkCost
    split_ifs with hglue hv
    · exact zero_le
    · rfl
    · exact False.elim (hv rfl)
  have hE := (chainEDistance_le_link g (v,x) (v,y)).trans hlink
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  change (graftedChainEDistance g (v,x) (v,y)).toReal≤dist x y
  simpa only [ENNReal.toReal_ofReal dist_nonneg] using hh

lemma actual_graftPiece_lipschitz (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) : LipschitzWith 1 (graftPiece g G v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one,one_mul] using actual_graftPiece_dist_le g G v x y

lemma actual_graftPiece_measurable (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) : Measurable (graftPiece g G v) :=
  (actual_graftPiece_lipschitz g G v).continuous.measurable

end WP.V5.Brownian.BC.GraftCommonArea
