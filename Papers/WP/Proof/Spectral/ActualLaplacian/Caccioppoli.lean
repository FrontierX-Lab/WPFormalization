import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCompactGreen

/-! A compact-cutoff energy inequality for the original quotient differential
expression. The derivative bound uses its hyperbolic gradient pairing. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory Set
open WP.Geometry.HyperbolicModel
open scoped ComplexConjugate MatrixGroups Topology UpperHalfPlane

namespace WP.V5.Task2.CriticalMoving.ActualOperator

private theorem negative_cutoff_direction_le (r d : ℝ) (a b : ℂ) :
    -(conj (((r ^ 2 : ℝ) : ℂ) * b + ((2 * r * d : ℝ) : ℂ) * a) * b).re ≤
      d ^ 2 * ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, zero_mul,
    mul_zero, sub_zero, zero_add, add_zero]
  nlinarith only [sq_nonneg (r * b.re + d * a.re), sq_nonneg (r * b.im + d * a.im)]

private theorem negative_cutoff_gradient_le {c : ℂ → ℝ} {U : ℂ → ℂ} (z : ℍ)
    (hc : DifferentiableAt ℝ c (z : ℂ)) (hU : DifferentiableAt ℝ U (z : ℂ)) :
    -(hyperbolicGradientPair (fun w => ((c w : ℂ) ^ 2) * U w) U z).re ≤
      (hyperbolicGradientPair (fun w => (c w : ℂ)) (fun w => (c w : ℂ)) z).re *
        ‖U (z : ℂ)‖ ^ 2 := by
  let C (w : ℂ) : ℂ := c w
  let r : ℝ := c (z : ℂ)
  let d (v : ℂ) : ℝ := fderiv ℝ c (z : ℂ) v
  let a := U (z : ℂ)
  let b (v : ℂ) : ℂ := fderiv ℝ U (z : ℂ) v
  have hC := Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) hc.hasFDerivAt
  change HasFDerivAt C (Complex.ofRealCLM.comp (fderiv ℝ c (z : ℂ))) (z : ℂ) at hC
  have hCd (v : ℂ) : fderiv ℝ C (z : ℂ) v = (d v : ℂ) := by
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hC.fderiv
  have hF (v : ℂ) :
      fderiv ℝ (fun w => (C w) ^ 2 * U w) (z : ℂ) v =
        ((r ^ 2 : ℝ) : ℂ) * b v + ((2 * r * d v : ℝ) : ℂ) * a := by
    simp only [pow_two]
    change fderiv ℝ (fun w => (C * C) w * U w) (z : ℂ) v = _
    rw [fderiv_fun_mul (hC.differentiableAt.mul hC.differentiableAt) hU]
    change ((C z * C z) • fderiv ℝ U (z : ℂ) + U z •
      fderiv ℝ (fun w => C w * C w) (z : ℂ)) v = _
    rw [
      fderiv_fun_mul hC.differentiableAt hC.differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hCd, Complex.ofReal_mul, Complex.ofReal_ofNat]
    change (r : ℂ) * (r : ℂ) * b v +
      a * ((r : ℂ) * (d v : ℂ) + (r : ℂ) * (d v : ℂ)) =
      (r : ℂ) * (r : ℂ) * b v + 2 * (r : ℂ) * (d v : ℂ) * a
    ring
  let P (v : ℂ) :=
    (conj (((r ^ 2 : ℝ) : ℂ) * b v + ((2 * r * d v : ℝ) : ℂ) * a) * b v).re
  have hMul (s : ℝ) (w : ℂ) : ((s : ℂ) * w).re = s * w.re := by
    simp [Complex.mul_re]
  have hPair : (hyperbolicGradientPair (fun w => (C w) ^ 2 * U w) U z).re =
      z.im ^ 2 * (P 1 + P Complex.I) := by
    simp only [hyperbolicGradientPair, gradientPair, hMul, hF, Complex.add_re, P, b]
  have hGrad : (hyperbolicGradientPair C C z).re =
      z.im ^ 2 * ((d 1) ^ 2 + (d Complex.I) ^ 2) := by
    simp only [hyperbolicGradientPair, gradientPair, hMul, hCd, Complex.add_re,
      Complex.conj_ofReal, Complex.ofReal_re, pow_two]
  have hSum : -(P 1 + P Complex.I) ≤ ((d 1) ^ 2 + (d Complex.I) ^ 2) * ‖a‖ ^ 2 := by
    calc
      -(P 1 + P Complex.I) = -P 1 + -P Complex.I := by ring
      _ ≤ (d 1) ^ 2 * ‖a‖ ^ 2 + (d Complex.I) ^ 2 * ‖a‖ ^ 2 :=
        add_le_add (negative_cutoff_direction_le r (d 1) a (b 1))
          (negative_cutoff_direction_le r (d Complex.I) a (b Complex.I))
      _ = _ := by ring
  change -(hyperbolicGradientPair (fun w => (C w) ^ 2 * U w) U z).re ≤
    (hyperbolicGradientPair C C z).re * ‖a‖ ^ 2
  rw [hPair, hGrad, ← mul_neg]
  exact (mul_le_mul_of_nonneg_left hSum (sq_nonneg z.im)).trans_eq (by ring)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A real compactly supported smooth cutoff controls its localized mass of a
`−1` PDE eigensection by its squared physical gradient bound times the full mass. -/
theorem smooth_cutoff_negative_eigen_mass_le
    {u : ActualPDE.Surface Γ → ℂ} (hu : ActualPDE.IsEigenSection Γ (-1) u)
    {χ : ActualPDE.Surface Γ → ℝ}
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ fun x => (χ x : ℂ))
      ActualPDE.upperHalfPlaneSet)
    (hχC : HasCompactSupport χ) {q : ℝ} (hq : 0 ≤ q)
    (hBound : ∀ᵐ z : ℍ ∂(volume.restrict (OrbitSurface.fundamentalDomain Γ)),
      (hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ fun x => (χ x : ℂ))
        (ActualPDE.zeroExtendedLift Γ fun x => (χ x : ℂ)) z).re ≤ q) :
    (∫ x, (χ x) ^ 2 * ‖u x‖ ^ 2 ∂ActualPDE.surfaceArea Γ) ≤
      q * ∫ x, ‖u x‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  classical
  let μ := ActualPDE.surfaceArea Γ
  let D := OrbitSurface.fundamentalDomain Γ
  let ν : Measure ℍ := volume.restrict D
  let π := OrbitSurface.projection Γ
  let U := ActualPDE.zeroExtendedLift Γ u
  let C := ActualPDE.zeroExtendedLift Γ fun x => (χ x : ℂ)
  let c (z : ℂ) := (C z).re
  let f (x : ActualPDE.Surface Γ) : ℂ := (χ x : ℂ) ^ 2 * u x
  let F := ActualPDE.zeroExtendedLift Γ f
  let G (z : ℍ) := hyperbolicGradientPair F U z
  let m (x : ActualPDE.Surface Γ) := (χ x) ^ 2 * ‖u x‖ ^ 2
  let n (x : ActualPDE.Surface Γ) := ‖u x‖ ^ 2
  have hCreal : (fun z => (c z : ℂ)) = C := by
    funext z
    by_cases hz : 0 < z.im <;> simp [C, c, ActualPDE.zeroExtendedLift, hz]
  have hCVal (z : ℂ) : (c z : ℂ) = C z := congrFun hCreal z
  have hF : F = fun z => (C z) ^ 2 * U z := by
    funext z
    by_cases hz : 0 < z.im <;> simp [F, C, U, f, ActualPDE.zeroExtendedLift, hz]
  have hFs : ContDiffOn ℝ (⊤ : ℕ∞) F ActualPDE.upperHalfPlaneSet := by
    rw [hF]
    exact (hχ.pow 2).mul hu.1.1
  have hFc : HasCompactSupport f := by
    apply hχC.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    exact fun hz => hx (by simp [f, hz])
  have hfCont : Continuous f := by
    apply (OrbitSurface.continuous_iff Γ f).mpr
    have h := hFs.continuousOn.comp_continuous
      (f := fun z : ℍ => (z : ℂ)) UpperHalfPlane.continuous_coe (fun z => z.im_pos)
    convert h using 1
    funext z
    simp [F, ActualPDE.zeroExtendedLift, z.im_pos]
  have hf : ActualPDE.IsSmoothSquareIntegrable Γ f :=
    ⟨hFs, hfCont.memLp_of_hasCompactSupport hFc⟩
  have hGreen := quotient_compact_green Γ f u (fun x => -u x) hf hu.1 hFc
    hu.1.2.aestronglyMeasurable.neg (fun z => by simpa using hu.2 z)
  change (∫ x, conj (f x) * -u x ∂μ) = ∫ z, G z ∂ν at hGreen
  have hMass (x : ActualPDE.Surface Γ) : conj (f x) * -u x = -((m x : ℝ) : ℂ) := by
    calc
      conj (f x) * -u x = -((χ x : ℂ) ^ 2 * (conj (u x) * u x)) := by
        simp [f, map_mul, map_pow, mul_assoc]
      _ = _ := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        simp only [m, Complex.ofReal_mul, Complex.ofReal_pow]
  simp_rw [hMass] at hGreen
  rw [integral_neg, integral_complex_ofReal] at hGreen
  have hn : Integrable n μ := (memLp_two_iff_integrable_sq_norm
    hu.1.2.aestronglyMeasurable).mp hu.1.2
  have hμ : μ = Measure.map π ν :=
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)
  have hπ : MeasurePreserving π ν μ :=
    ⟨OrbitSurface.measurable_projection Γ, hμ.symm⟩
  have hnπ : Integrable (fun z => n (π z)) ν := hπ.integrable_comp_of_integrable hn
  have hnMap : (∫ z, n (π z) ∂ν) = ∫ x, n x ∂μ := by
    rw [hμ] at hn ⊢
    exact (integral_map hπ.measurable.aemeasurable hn.aestronglyMeasurable).symm
  have hUpper : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hPoint (z : ℍ) :
      -(G z).re ≤ (hyperbolicGradientPair C C z).re * n (π z) := by
    have hz : (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet := z.im_pos
    have hCz : DifferentiableAt ℝ C (z : ℂ) :=
      (hχ.contDiffAt (hUpper.mem_nhds hz)).differentiableAt (by simp)
    have hUz : DifferentiableAt ℝ U (z : ℂ) :=
      (hu.1.1.contDiffAt (hUpper.mem_nhds hz)).differentiableAt (by simp)
    have hcz : DifferentiableAt ℝ c (z : ℂ) :=
      (Complex.reCLM.hasFDerivAt.comp (z : ℂ) hCz.hasFDerivAt).differentiableAt
    have he := negative_cutoff_gradient_le z hcz hUz
    simp only [hCreal, hCVal] at he
    simpa only [G, hF, n, U, π, zeroExtendedLift_coe] using he
  have hPointBound : ∀ᵐ z ∂ν, -(G z).re ≤ q * n (π z) := by
    filter_upwards [hBound] with z hz
    exact (hPoint z).trans (mul_le_mul_of_nonneg_right hz (sq_nonneg ‖u (π z)‖))
  change (∫ x, m x ∂μ) ≤ q * ∫ x, n x ∂μ
  by_cases hGI : Integrable G ν
  · have hRe : -(∫ x, m x ∂μ) = (∫ z, G z ∂ν).re := by
      simpa only [Complex.neg_re, Complex.ofReal_re] using congrArg Complex.re hGreen
    have hInt : (∫ x, m x ∂μ) = ∫ z, -(G z).re ∂ν := by
      rw [integral_neg]
      change (∫ x, m x ∂μ) = -(∫ z, RCLike.re (G z) ∂ν)
      rw [integral_re hGI]
      simpa only [neg_neg, RCLike.re_to_complex] using congrArg Neg.neg hRe
    calc
      _ = ∫ z, -(G z).re ∂ν := hInt
      _ ≤ ∫ z, q * n (π z) ∂ν := integral_mono_ae hGI.re.neg (hnπ.const_mul q) hPointBound
      _ = _ := by rw [integral_const_mul, hnMap]
  · rw [integral_undef hGI] at hGreen
    have hz : (∫ x, m x ∂μ) = 0 := by
      simpa using congrArg Complex.re hGreen
    rw [hz]
    exact mul_nonneg hq (integral_nonneg fun x => sq_nonneg ‖u x‖)

end WP.V5.Task2.CriticalMoving.ActualOperator
