import Mathlib
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryWeightedProductMoments

/-! The independent uniform ternary labels have uniformly controlled weighted sums. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.BC.OrdinaryOffspring

namespace Mark

def step (u : Fin 3) : ℝ := (u.val : ℝ) - 1

def momentCost : ℝ := Nat.factorial 24 * (2 * Real.exp 1)

theorem momentCost_pos : 0 < momentCost := by unfold momentCost; positivity

private theorem mgf (t : ℝ) (ht : |t| ≤ 1) :
    (∫ u, Real.exp (t * step u) ∂(PMF.uniformOfFintype (Fin 3)).toMeasure) ≤
      Real.exp (1 * t ^ 2) := by
  have h₁ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  have h₂ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-t| ≤ 1 by rwa [abs_neg]))).2
  rw [PMF.integral_eq_sum, Fin.sum_univ_three]
  norm_num [step, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  linarith [sq_nonneg t, Real.add_one_le_exp (t ^ 2)]

variable {m : ℕ}

theorem product_measure (m : ℕ) :
    (PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure =
      Measure.pi (fun _ : Fin m => (PMF.uniformOfFintype (Fin 3)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]

private theorem normalized {a : Fin m → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1) :
    (∫ x, |∑ i, a i * step (x i)| ^ 24
      ∂(PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure) ≤ momentCost := by
  rw [product_measure]
  have h := weightedProduct_abs_moment_of_local_mgf (PMF.uniformOfFintype (Fin 3)).toMeasure
    step (measurable_of_countable _) a ha 1 zero_lt_one 1 zero_le_one
    (fun _ _ => Integrable.of_finite) mgf 24
  simpa only [one_pow, div_one, mul_one, momentCost] using h.2

theorem weighted (a : Fin m → ℝ) {D : ℝ} (hD : 0 < D) (ha : ∑ i, a i ^ 2 ≤ D) :
    (∫ x, |∑ i, a i * step (x i)| ^ 24
      ∂(PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure) ≤ momentCost * D ^ 12 := by
  let b (i) := a i / Real.sqrt D
  have hr := Real.sqrt_pos.mpr hD
  have hb : ∑ i, b i ^ 2 ≤ 1 := by
    simp only [b, div_pow, Real.sq_sqrt hD.le, ← Finset.sum_div]
    exact (div_le_one hD).mpr ha
  have h (x : Fin m → Fin 3) :
      |∑ i, a i * step (x i)| ^ 24 = |∑ i, b i * step (x i)| ^ 24 * D ^ 12 := by
    have he : ∑ i, a i * step (x i) = (∑ i, b i * step (x i)) * Real.sqrt D := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold b
      field_simp
    rw [he, abs_mul, abs_of_pos hr, mul_pow, show (24 : ℕ) = 2 * 12 by decide,
      pow_mul (Real.sqrt D), Real.sq_sqrt hD.le]
  simp_rw [h]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (normalized hb) (by positivity)

theorem tail (a : Fin m → ℝ) {D v : ℝ} (hD : 0 < D) (hv : 0 < v)
    (ha : ∑ i, a i ^ 2 ≤ D) :
    (PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure
      {x | v ≤ |∑ i, a i * step (x i)|} ≤ ENNReal.ofReal (momentCost * D ^ 12 / v ^ 24) := by
  let μ := (PMF.uniformOfFintype (Fin m → Fin 3)).toMeasure
  let X (x : Fin m → Fin 3) := |∑ i, a i * step (x i)| ^ 24
  have hi : Integrable X μ := Integrable.of_finite
  have hn : ∀ x, 0 ≤ X x := fun _ => by unfold X; positivity
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hi (v ^ 24)
  have hc := momentCost_pos
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  apply (le_div_iff₀' (pow_pos hv 24)).mpr
  refine le_trans ?_ (hMarkov.trans (weighted a hD ha))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono (μ := μ) ?_
  exact fun _ hx => pow_le_pow_left₀ hv.le hx _

end Mark
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
