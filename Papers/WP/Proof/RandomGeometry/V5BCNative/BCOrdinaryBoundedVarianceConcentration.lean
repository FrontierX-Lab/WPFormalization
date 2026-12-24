import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A variance-sensitive Chernoff bound for the different independent
local factors of a conditional signed spatial displacement. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Bounded centered real observations have a quadratic MGF bound at
parameters for which the rescaled observation has absolute value at most one. -/
theorem centered_bounded_mgf_le_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Measurable X) (L t : ℝ)
    (hB : ∀ᵐ w ∂μ, |X w| ≤ L) (hm : (∫ w, X w ∂μ) = 0) (hTime : |t| * L ≤ 1) :
    Integrable (fun w => Real.exp (t*X w)) μ ∧
      mgf X μ t ≤ Real.exp (t^2 * ∫ w, (X w)^2 ∂μ) := by
  have hXInt : Integrable X μ :=
    Integrable.of_bound hX.aestronglyMeasurable L (by simpa [Real.norm_eq_abs] using hB)
  have hX2 : Integrable (fun w => X w^2) μ := by
    refine Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (L^2) ?_
    filter_upwards [hB] with w hw
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hSmall : ∀ᵐ w ∂μ, |t*X w| ≤ 1 := by
    filter_upwards [hB] with w hw
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hTime
  have hExp : Integrable (fun w => Real.exp (t*X w)) μ := by
    refine Integrable.of_bound ((hX.const_mul t).exp).aestronglyMeasurable (Real.exp 1) ?_
    filter_upwards [hSmall] with w hw
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hw)
  refine ⟨hExp,?_⟩
  have hLinear : Integrable (fun w => 1+t*X w) μ := (integrable_const _).add (hXInt.const_mul _)
  have hQuad := hX2.const_mul (t^2)
  have hMajor :
      mgf X μ t ≤ ∫ w, (1+t*X w) + t^2*(X w)^2 ∂μ := by
    refine integral_mono_ae hExp (hLinear.add hQuad) ?_
    filter_upwards [hSmall] with w hw
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hw)
    rw [mul_pow] at h
    linarith only [h]
  have hInt :
      (∫ w, (1+t*X w) + t^2*(X w)^2 ∂μ) = 1 + t^2 * ∫ w, (X w)^2 ∂μ := by
    rw [integral_add hLinear hQuad,integral_add (integrable_const 1) (hXInt.const_mul t),
      integral_const,integral_const_mul,integral_const_mul,hm]
    simp
  rw [hInt] at hMajor
  refine hMajor.trans ?_
  simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (t^2 * ∫ w, (X w)^2 ∂μ)

/-- Conditional finite sums can use distinct local variances. Their
two-sided Chernoff bound uses the sum of those variances. -/
theorem independent_centered_bounded_sum_variance_tail {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (X : ι → Ω → ℝ)
    (hInd : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (L t ε : ℝ) (ht : 0 ≤ t) (hTime : t * L ≤ 1)
    (hB : ∀ i ∈ s, ∀ᵐ w ∂μ, |X i w| ≤ L)
    (hm : ∀ i ∈ s, (∫ w, X i w ∂μ) = 0) :
    μ.real {w | ε ≤ |∑ i ∈ s, X i w|} ≤
      2 * Real.exp (-t*ε + t^2*(∑ i ∈ s, ∫ w, (X i w)^2 ∂μ)) := by
  let V (i : ι) := ∫ w, (X i w)^2 ∂μ
  let Y : Ω → ℝ := ∑ i ∈ s, X i
  let H := Real.exp (-t*ε + t^2 * ∑ i ∈ s, V i)
  have hM (u : ℝ) (hu : |u| * L ≤ 1) :
      Integrable (fun w => Real.exp (u*Y w)) μ ∧
        mgf Y μ u ≤ Real.exp (u^2 * ∑ i ∈ s, V i) := by
    have hEach (i : ι) (hi : i ∈ s) :=
      centered_bounded_mgf_le_variance μ (X i) (hX i) L u (hB i hi) (hm i hi) hu
    refine ⟨hInd.integrable_exp_mul_sum hX (fun i hi => (hEach i hi).1),?_⟩
    change mgf (∑ i ∈ s, X i) μ u ≤ _
    rw [hInd.mgf_sum hX s,Finset.mul_sum,Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i hi => (hEach i hi).2)
  have hPosProof := hM t (by simpa only [abs_of_nonneg ht] using hTime)
  have hNegProof := hM (-t) (by simpa only [abs_neg,abs_of_nonneg ht] using hTime)
  let A : Set Ω := {w | ε ≤ Y w}
  let B : Set Ω := {w | Y w ≤ -ε}
  have hA : μ.real A ≤ H := calc
    _ ≤ Real.exp (-t*ε)*mgf Y μ t := measure_ge_le_exp_mul_mgf ε ht hPosProof.1
    _ ≤ Real.exp (-t*ε)*Real.exp (t^2 * ∑ i ∈ s, V i) :=
      mul_le_mul_of_nonneg_left hPosProof.2 (Real.exp_nonneg _)
    _ = H := (Real.exp_add _ _).symm
  have hB' : μ.real B ≤ H := calc
    _ ≤ Real.exp (-(-t)*(-ε))*mgf Y μ (-t) :=
      measure_le_le_exp_mul_mgf (-ε) (neg_nonpos.mpr ht) hNegProof.1
    _ ≤ Real.exp (-(-t)*(-ε)) * Real.exp ((-t)^2 * ∑ i ∈ s, V i) :=
      mul_le_mul_of_nonneg_left hNegProof.2 (Real.exp_nonneg _)
    _ = H := by rw [←Real.exp_add,show -(-t)*(-ε) = -t*ε by ring,neg_sq]
  have hSub : {w | ε ≤ |Y w|} ⊆ A ∪ B := by
    intro w hw
    change ε ≤ |Y w| at hw
    by_cases hy : 0 ≤ Y w
    · exact Or.inl (by rwa [abs_of_nonneg hy] at hw)
    · apply Or.inr
      change Y w ≤ -ε
      rw [abs_of_neg (lt_of_not_ge hy)] at hw
      linarith only [hw]
  simp_rw [←Finset.sum_apply]
  change μ.real {w | ε ≤ |Y w|} ≤ 2*H
  exact ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans
    (by linarith only [hA,hB'])

end WP.V5.Brownian.BC.OrdinaryOffspring
