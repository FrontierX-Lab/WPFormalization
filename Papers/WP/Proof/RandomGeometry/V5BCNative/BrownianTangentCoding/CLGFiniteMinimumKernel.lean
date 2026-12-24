import Papers.WP.Proof.Probability.OriginalPositiveBridgeMinimum

/-! The exact finite middle-minimum density as a jointly measurable
function of the two observed window endpoints and the minimum. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- The conditional minimum density of the finite positive scalar bridge. -/
def clgFiniteMinimumDensity (s : ℝ≥0) (x y z : ℝ) : ℝ≥0∞ :=
  (Ioo 0 (min x y)).indicator (fun v => ENNReal.ofReal
    (positiveBridgeMinimumRawDensity s x y v / (1-positiveBridgeMinimumAntiderivative s x y 0))) z

theorem measurable_clgFiniteMinimumDensity {A : Type*} [MeasurableSpace A]
    (s : ℝ≥0) {x y z : A → ℝ} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun q => clgFiniteMinimumDensity s (x q) (y q) (z q)) := by
  let W : Set A := {q | 0 < z q ∧ z q < min (x q) (y q)}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_const hz).inter (measurableSet_lt hz (hx.min hy))
  let F (q : A) := ENNReal.ofReal
    (positiveBridgeMinimumRawDensity s (x q) (y q) (z q) /
      (1-positiveBridgeMinimumAntiderivative s (x q) (y q) 0))
  have hF : Measurable F := by
    unfold F positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
    fun_prop
  have h : (fun q => clgFiniteMinimumDensity s (x q) (y q) (z q)) = W.indicator F := by
    funext q
    by_cases hq : q ∈ W
    · have hq' : z q ∈ Ioo 0 (min (x q) (y q)) := hq
      simp only [clgFiniteMinimumDensity,indicator_of_mem hq',indicator_of_mem hq,F]
    · have hq' : z q ∉ Ioo 0 (min (x q) (y q)) := hq
      simp only [clgFiniteMinimumDensity,indicator_of_notMem hq',indicator_of_notMem hq]
  rw [h]
  exact hF.indicator hW

/-- A Borel measure form of the finite minimum kernel at positive observed endpoints. -/
theorem originalPositiveBridgeKernel_minimum_withDensity (s : ℝ≥0) (hs : 0 < s)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (originalPositiveBridgeKernel s (x,y)).map (compactWienerMinimum s) =
      volume.withDensity (clgFiniteMinimumDensity s x y) := by
  let d := 1-positiveBridgeMinimumAntiderivative s x y 0
  let q (z : ℝ) := ENNReal.ofReal (positiveBridgeMinimumRawDensity s x y z)
  have hDen : 0 < d := by
    unfold d positiveBridgeMinimumAntiderivative
    simp only [sub_zero]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hx) hy)
        (by exact_mod_cast hs)))
  have hq : Measurable q := by
    unfold q positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
    fun_prop
  have hWeight : (fun z => ENNReal.ofReal (positiveBridgeMinimumRawDensity s x y z / d)) =
      (ENNReal.ofReal d)⁻¹ • q := by
    funext z
    change ENNReal.ofReal (positiveBridgeMinimumRawDensity s x y z / d) =
      (ENNReal.ofReal d)⁻¹ * ENNReal.ofReal (positiveBridgeMinimumRawDensity s x y z)
    rw [ENNReal.ofReal_div_of_pos hDen,div_eq_mul_inv,mul_comm]
  change _ = volume.withDensity ((Ioo 0 (min x y)).indicator
    (fun z => ENNReal.ofReal (positiveBridgeMinimumRawDensity s x y z / d)))
  rw [originalPositiveBridgeKernel_minimum_law s hs x y hx hy,
    withDensity_indicator measurableSet_Ioo,hWeight,withDensity_smul _ hq]

end WP.V5.Brownian.TangentCoding
