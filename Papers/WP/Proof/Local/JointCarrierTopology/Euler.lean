import Papers.WP.Proof.Critical.ShortConfigurationRecordingRegionIdentification

noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
namespace WP.V5.Stage1.JointTopology
open WP.External.HyperbolicPacking

/-- The finite topological cap is chosen from a physical AREA budget.
It is not chosen from the positive boundary length. -/
def eulerCap (A : ℝ) : ℕ:=Nat.ceil (max A 0/(2*Real.pi))

lemma negativeEuler_le_of_physical_area (B : BorderedGeometry.{u,v}) (A : ℝ)
    (hArea : B.surface.area univ≤ENNReal.ofReal A) : B.negativeEuler≤eulerCap A := by
  have ha := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  have harea : (B.surface.area univ).toReal≤4*(max A 0/4) := by
    have ha' : (B.surface.area univ).toReal≤ max A 0 := by simpa only [ENNReal.toReal_ofReal'] using ha
    nlinarith
  have hm:=WP.Critical.ShortConfiguration.negativeEuler_le_of_area_le B (max A 0/4) harea
  have hr : (B.negativeEuler:ℝ)≤ max A 0/(2*Real.pi) := by
    convert hm using 1
    ring
  exact_mod_cast hr.trans (Nat.le_ceil _)

lemma complexity_le_of_negativeEuler_le (B : BorderedGeometry.{u,v}) (M : ℕ)
    (hM : B.negativeEuler≤M) : 2*B.genus+B.cusps+B.boundaries≤M+2 := by
  have he:=B.euler_eq
  omega

/-- All original genus/cusp/formal-boundary metadata are bounded by the
SAME physical area cap, without inventing type/end identifications. -/
theorem topology_bounds_of_physical_area (B : BorderedGeometry.{u,v}) (A : ℝ)
    (hArea : B.surface.area univ≤ENNReal.ofReal A) :
    B.negativeEuler≤eulerCap A ∧
    2*B.genus+B.cusps+B.boundaries≤eulerCap A+2 ∧
    B.genus+B.boundaries≤eulerCap A+2 ∧
    B.genus≤eulerCap A+2 ∧ B.cusps≤eulerCap A+2 ∧ B.boundaries≤eulerCap A+2 := by
  have hm:=negativeEuler_le_of_physical_area B A hArea
  have he:=complexity_le_of_negativeEuler_le B (eulerCap A) hm
  omega

end WP.V5.Stage1.JointTopology
