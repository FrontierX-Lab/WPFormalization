import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleReferenceLift

/-! A genuinely constructed closed lift on the full convex parameter domain.
Convexity and the proved root-free contour ensure the normalized ratio avoids
the slit. This bypasses any assumed winding number or assumed closed lift. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

def circleFiberRatio (s z : ℂ) : ℂ :=
  nativeCubic (circleCoordinate z) s / nativeCubic (circleCoordinate z) circleReference

/-- If the ratio were nonpositive real, its segment to 1 would give a zero
at a parameter in the actual convex domain. -/
theorem circleFiberRatio_real_slit {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    circleFiberRatio s (t : ℂ) ∈ slitPlane := by
  let u := circleCoordinate (t : ℂ)
  let q := circleFiberRatio s (t : ℂ)
  have href := circle_cubic_parameter_ne_zero circleReference_mem t
  by_contra hbad
  have hbad' : q.re ≤ 0 ∧ q.im = 0 := by
    change ¬(0 < q.re ∨ q.im ≠ 0) at hbad
    push Not at hbad
    exact hbad
  let a : ℝ := -q.re
  have ha : 0 ≤ a := neg_nonneg.mpr hbad'.1
  have had : a + 1 ≠ 0 := by positivity
  have hq : q = -(a : ℂ) := by
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.ofReal_re]
      dsimp [a]
      ring
    · simpa only [Complex.neg_im, Complex.ofReal_im, neg_zero] using hbad'.2
  let A : ℝ := a / (a + 1)
  let B : ℝ := 1 / (a + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum : A + B = 1 := by dsimp [A,B]; field_simp
  have hm := circleParameterDomain_convex circleReference_mem hs hA hB hsum
  apply circle_cubic_ne_zero hm (circleCoordinate_real_circle t)
  have hf : nativeCubic u s = q * nativeCubic u circleReference := by
    dsimp only [q, circleFiberRatio, u]
    exact (div_mul_cancel₀ _ href).symm
  have he : nativeCubic u (A • circleReference + B • s) =
      (A : ℂ) * nativeCubic u circleReference + (B : ℂ) * nativeCubic u s := by
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hsum
    simp only [Complex.ofReal_add, Complex.ofReal_one] at hc
    simp only [nativeCubic, Complex.real_smul]
    linear_combination -(u ^ 3 / 3 + u ^ 2) * hc
  change nativeCubic u (A • circleReference + B • s) = 0
  rw [he, hf, hq]
  dsimp only [A,B]
  push_cast
  have hadC : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast had
  field_simp [hadC]
  ring

def circleLiftRoot (s z : ℂ) : ℂ := circleReferenceRoot z * sqrt (circleFiberRatio s z)

lemma circleLiftRoot_square (s : ℂ) (t : ℝ) :
    circleLiftRoot s (t : ℂ) ^ 2 = nativeCubic (circleCoordinate (t : ℂ)) s := by
  have hq (z : ℂ) : sqrt z ^ 2 = z :=
    Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)
  unfold circleLiftRoot
  rw [mul_pow, hq, circleReferenceRoot_square]
  unfold circleFiberRatio
  field_simp [circle_cubic_parameter_ne_zero circleReference_mem t]

lemma circleLiftRoot_real_ne_zero {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    circleLiftRoot s (t : ℂ) ≠ 0 := by
  intro h
  have he := circleLiftRoot_square s t
  rw [h, zero_pow (by omega : 2 ≠ 0)] at he
  exact circle_cubic_parameter_ne_zero hs t he.symm

lemma circleLiftRoot_periodic (s z : ℂ) : circleLiftRoot s (z + 1) = circleLiftRoot s z := by
  simp only [circleLiftRoot, circleFiberRatio, circleCoordinate_periodic,
    circleReferenceRoot_periodic]

lemma circleLiftRoot_reference (t : ℝ) :
    circleLiftRoot circleReference (t : ℂ) = circleReferenceRoot (t : ℂ) := by
  simp only [circleLiftRoot, circleFiberRatio,
    div_self (circle_cubic_parameter_ne_zero circleReference_mem t), sqrt_one, mul_one]

lemma circleLiftRoot_real_analytic {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    AnalyticAt ℂ (circleLiftRoot s) (t : ℂ) := by
  have hc (q : ℂ) : AnalyticAt ℂ (fun z => nativeCubic (circleCoordinate z) q) (t : ℂ) := by
    exact ((((circleCoordinate_analytic _).pow 3).div_const (c := 3)).add
      ((circleCoordinate_analytic _).pow 2)).add analyticAt_const
  have hrat : AnalyticAt ℂ (circleFiberRatio s) (t : ℂ) :=
    (hc s).div (hc circleReference) (circle_cubic_parameter_ne_zero circleReference_mem t)
  have hsqrt := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (circleFiberRatio_real_slit hs t)
  exact (circleReferenceRoot_real_analytic t).mul
    (hsqrt.comp (f := circleFiberRatio s) hrat)

lemma circleLiftRoot_real_continuous {s : ℂ} (hs : s ∈ circleParameterDomain) :
    Continuous (fun t : ℝ => circleLiftRoot s (t : ℂ)) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (circleLiftRoot_real_analytic hs t).differentiableAt.hasDerivAt.comp_ofReal.continuousAt

lemma circleLiftRoot_real_hasDerivAt {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleLiftRoot s (x : ℂ))
      (deriv (circleLiftRoot s) (t : ℂ)) t :=
  (circleLiftRoot_real_analytic hs t).differentiableAt.hasDerivAt.comp_ofReal

lemma circleLiftRoot_real_derivative_continuous {s : ℂ} (hs : s ∈ circleParameterDomain) :
    Continuous (fun t : ℝ => deriv (circleLiftRoot s) (t : ℂ)) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    ((circleLiftRoot_real_analytic hs t).deriv.continuousAt.comp
      Complex.continuous_ofReal.continuousAt)

lemma circleLiftRoot_parameter_analytic {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    AnalyticAt ℂ (fun q => circleLiftRoot q (t : ℂ)) s := by
  have hrat : AnalyticAt ℂ (fun q => circleFiberRatio q (t : ℂ)) s := by
    exact ((analyticAt_const.add analyticAt_const).add analyticAt_id).div_const
  have hsqrt := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (circleFiberRatio_real_slit hs t)
  exact analyticAt_const.mul
    (hsqrt.comp (f := fun q : ℂ => circleFiberRatio q (t : ℂ)) hrat)

/-- Exact lift into the same actual Mathlib Weierstrass fiber. -/
theorem circleLiftRoot_nonsingular {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    (nativeWeierstrass s).toAffine.Nonsingular (circleCoordinate (t : ℂ))
      (((Real.sqrt 3 : ℝ) : ℂ) * circleLiftRoot s (t : ℂ)) := by
  have he := (nativeWeierstrass_equation_iff _ _ _).mpr (circleLiftRoot_square s t)
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (circleParameter_elliptic hs).isUnit.ne_zero).mp he

end WP.Analysis.PainleveNativeCircle
