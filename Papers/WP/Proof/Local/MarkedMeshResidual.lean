import Papers.WP.Proof.Local.MarkedMeshMixture

/-! The residual band controls both the endpoint and the length ratio. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open private wordLength measurable_wordLength from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit

local instance meshResSpace : MeasurableSpace C(I, ℝ) := borel _
local instance meshResBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

def lengthFactor (B : ℝ) := (1+B) / actualBCMarkedRedMean

theorem lengthFactor_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ lengthFactor B :=
  div_nonneg (by positivity) actualBCMarkedRedMean_mem_unit.1.le

theorem residual_length {N : ℕ} (hn : 0 < N) {t : FiniteTree}
    (hL : t.1.numLeaves = N) (hd : N ≤ wordLength t) {B : ℝ}
    (hb : |originalOrdinaryMarkedScaledRedResidual t| ≤ B) :
    Real.sqrt (wordLength t) ≤ lengthFactor B * Real.sqrt N := by
  let n := wordLength t
  let r := actualBCMarkedRedMean
  have hr : 0 < r := actualBCMarkedRedMean_mem_unit.1
  have hB := (abs_nonneg _).trans hb
  have ha : 1 ≤ Real.sqrt (N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hs : Real.sqrt (N:ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt (Nat.cast_le.mpr hd)
  have hp := zero_lt_one.trans_le ha
  have he : -B ≤ ((N:ℝ) - n * r) / Real.sqrt n := by
    simp only [originalOrdinaryMarkedScaledRedResidual,ordinaryMarkedLeafResidual,hL] at hb
    exact (abs_le.mp hb).1
  have hl := (le_div_iff₀ (hp.trans_le hs)).mp he
  change Real.sqrt n ≤ (1+B) / r * Real.sqrt N
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ (hp.trans_le hs)
  have h₁ := mul_le_mul_of_nonneg_left hs hp.le
  have h₂ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB ha) (hp.trans_le hs).le
  have h₃ := congrArg (fun z => z * r) (Real.sq_sqrt (Nat.cast_nonneg n))
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
