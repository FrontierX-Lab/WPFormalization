import Papers.WP.Proof.Spectral.Huang.WeakKernelBase

/-! The contribution of the constant eigenfunction to a positive polynomial
on a noncompact finite-area quotient. No moduli-space source is used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Polynomial
open scoped CStarAlgebra InnerProductSpace MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral

private theorem weak_polynomial_constant_lower
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) (hSelf : IsSelfAdjoint M) (hNonneg : 0 ≤ M) (a : ℝ)
    (hLe : M ≤ algebraMap ℝ (E →L[ℂ] E) a)
    (e : E) (he : M e = (a : ℂ) • e)
    (p : Polynomial ℝ) (hp : ∀ x ∈ Icc 0 a, 0 ≤ p.eval x) (v : E) :
    p.eval a / ‖e‖ ^ 2 * ‖inner ℂ e v‖ ^ 2 ≤ (inner ℂ v (aeval M p v)).re := by
  let q := Real.sqrt ∘ (fun x : ℝ => p.eval x)
  have hq : Continuous q := Real.continuous_sqrt.comp p.continuous
  let U := cfc (p := IsSelfAdjoint) q M
  have hU : IsSelfAdjoint U := cfc_predicate q M
  have hSquare : U * U = aeval M p := by
    have hRange : spectrum ℝ M ⊆ Icc 0 a := fun x hx =>
      ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) M hSelf).mp hNonneg x hx,
        (le_algebraMap_iff_spectrum_le hSelf).mp hLe x hx⟩
    change cfc q M * cfc q M = aeval M p
    rw [← cfc_polynomial p M hSelf, ← cfc_mul q q M hq.continuousOn hq.continuousOn]
    apply cfc_congr
    intro x hx
    exact Real.mul_self_sqrt (hp x (hRange hx))
  rw [← hSquare]
  change _ ≤ (inner ℂ v (U (U v))).re
  rw [← ContinuousLinearMap.adjoint_inner_left U, hU.adjoint_eq]
  rw [show (inner ℂ (U v) (U v)).re = ‖U v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  by_cases ha : 0 < p.eval a
  · have hEig : U e = (q a : ℂ) • e :=
      selfAdjoint_cfc_apply_eigen M hSelf e a he q hq
        ((Real.hasDerivAt_sqrt ha.ne').differentiableAt.comp a p.differentiable.differentiableAt)
    have hCS := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) e (U v)) 2
    rw [← ContinuousLinearMap.adjoint_inner_left U, hU.adjoint_eq, hEig, inner_smul_left,
      norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_pow] at hCS
    have hsq : q a ^ 2 = p.eval a := Real.sq_sqrt ha.le
    rw [hsq] at hCS
    rcases (sq_nonneg ‖e‖).eq_or_lt with hz | hz
    · rw [← hz, div_zero, zero_mul]
      positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hz, mul_comm (‖U v‖ ^ 2)]
    exact hCS
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (sq_nonneg _))
      (sq_nonneg _)).trans (sq_nonneg _)

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
  [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group

include hG hNC in
/-- The diagonal lower bound before localization. The exact constant evaluation
is divided by the actual area of this same quotient. -/
theorem native_abel_constant_lower (b : HuangBump) (p : Polynomial ℝ)
    (hp : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x)
    (v : Q → ℂ) (hv : Continuous v) (M : ℝ) (hMv : ∀ q : Q, ‖v q‖ ≤ M)
    (hV : MemLp v 2 μ) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    (Polynomial.X * p).eval (huangMultiplierA b) / (μ).real univ * ‖∫ x, v x ∂μ‖ ^ 2 ≤
      (∫ x, inner ℂ (v x) (∫ y, (orbitAbelKernel l.group f x y : ℂ) * v y ∂μ) ∂μ).re := by
  dsimp only
  let e := ActualOperator.oneL2 l.group
  let T := nativeHuangMultiplier l.group hG hNC (traceMovingMultiplier b)
  have he : T e = (huangMultiplierA b : ℂ) • e := by
    simpa only [e, T, trace_moving_multiplier_endpoint] using
      nativeHuangMultiplier_constant l.group hG hNC (traceMovingMultiplier b)
  have he1 : ⇑e =ᵐ[μ] (fun _ => (1 : ℂ)) :=
    MemLp.coeFn_toLp (memLp_const _)
  have hnorm : ‖e‖ ^ 2 = (μ).real univ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
    have h : (fun x => inner ℂ (e x) (e x)) =ᵐ[μ] (fun _ => (1 : ℂ)) := by
      filter_upwards [he1] with x hx
      rw [hx, RCLike.inner_apply, map_one, mul_one]
    rw [integral_congr_ae h, integral_const]
    simp
  have hint : inner ℂ e (hV.toLp v) = ∫ x, v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he1, hV.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, map_one, mul_one]
  have hpos := nativeHuangMultiplier_positive l.group hG hNC (traceMovingMultiplier b)
  rw [trace_moving_multiplier_endpoint] at hpos
  have h := weak_polynomial_constant_lower T
    (nativeHuangMultiplier_selfAdjoint l.group hG hNC _) hpos.1 _ hpos.2 e he
    (Polynomial.X * p) hp (hV.toLp v)
  rw [hnorm, hint] at h
  have hK := originalNativeHuangPolynomial_inner_eq_full_Abel_kernel
    Γ l hG hNC b p v v hv hv M M hMv hMv hV hV
  dsimp only at hK
  rw [← hK]
  exact h

end WP.V5.AmbientSpectral
