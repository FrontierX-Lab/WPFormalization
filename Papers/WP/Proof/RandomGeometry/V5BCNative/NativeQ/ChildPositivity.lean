import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.Cells

/-! Positive exact finite-size masses of the FIXED ordinary pi/2 child law,
using the already proved positive angular cell of one actual comb shape.
No critical normalization or coefficient asymptotic is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeQ
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

theorem ordinary_shape_mass_pos (s : Shape) : 0 < ordinaryChildLaw {t | t.1 = s} := by
  rw [ordinaryChildLaw_shape_mass]
  apply bot_lt_iff_ne_bot.mpr
  apply mul_ne_zero
  · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · apply mul_ne_zero
    · exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr
        (by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos)))
    · apply ne_of_gt
      rw [← legacy_cellMeasure]
      exact WP.V5.BC.cellMeasure_univ_pos _ s (by constructor <;> linarith [Real.pi_pos])

theorem ordinaryLeafMass_pos (m : ℕ) (hm : 0 < m) : 0 < ordinaryLeafMass m := by
  let s : Shape := WP.V5.BC.combShape (m-1)
  have hs : s.numLeaves = m := by
    rw [WP.V5.BC.combShape_numLeaves]
    omega
  apply lt_of_lt_of_le (ordinary_shape_mass_pos s)
  apply measure_mono
  intro t ht
  change t.1 = s at ht
  change t.1.numLeaves = m
  rw [ht,hs]

end WP.V5.Brownian.BC.NativeQ
