import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralParameterCompatibility

/-! The exact fifth-root rotation of the normalized scalar and its Lax pair. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix
open PainleveGIKMActual

/-- The parameter rotation of the original indexed Painlevé family. -/
def kapaevRotation (k : ℤ) : ℂ :=
  exp (-I * ((4 * Real.pi * k / 5 : ℝ) : ℂ))

@[simp] lemma kapaevRotation_ne_zero (k : ℤ) : kapaevRotation k ≠ 0 := exp_ne_zero _

@[simp] lemma kapaevRotation_pow_five (k : ℤ) : kapaevRotation k ^ 5 = 1 := by
  rw [kapaevRotation, ← exp_nat_mul]
  change exp ((5 : ℂ) * _) = _
  rw [show (5 : ℂ) * (-I * ((4 * Real.pi * k / 5 : ℝ) : ℂ)) =
    (-(2 * k) : ℤ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
  rw [exp_int_mul, show (2 : ℂ) * (Real.pi : ℂ) * I =
    (Real.pi : ℂ) * I + (Real.pi : ℂ) * I by ring, exp_add, exp_pi_mul_I]
  norm_num

/-- The exact original scalar rotates on the same family and the same
Kapaev normalization, including its specified global values. -/
theorem actualKapaevY_rotation (k : ℤ) (x : ℂ) :
    actualKapaevY k x = kapaevRotation k ^ 2 * actualKapaevY 0 (kapaevRotation k * x) := by
  have hη : kapaevRotation k ^ 2 = exp (-I * ((8 * Real.pi * k / 5 : ℝ) : ℂ)) := by
    rw [kapaevRotation, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold actualKapaevY
  rw [family_rotation k (kapaevScale * x), ← hη]
  change kapaevScale ^ 2 *
      (kapaevRotation k ^ 2 * family 0 (kapaevRotation k * (kapaevScale * x))) =
    kapaevRotation k ^ 2 * (kapaevScale ^ 2 * family 0 (kapaevScale * (kapaevRotation k * x)))
  rw [show kapaevRotation k * (kapaevScale * x) = kapaevScale * (kapaevRotation k * x) by ring]
  ring

/-- The original regular loci rotate with the actual scalar functions. -/
theorem actualKapaevRegularSet_rotation_iff (k : ℤ) (x : ℂ) :
    x ∈ actualKapaevRegularSet k ↔ kapaevRotation k * x ∈ actualKapaevRegularSet 0 := by
  rw [← actualKapaevY_analytic_iff, ← actualKapaevY_analytic_iff]
  have hn := kapaevRotation_ne_zero k
  have hmul : AnalyticAt ℂ (fun z : ℂ => kapaevRotation k * z) x :=
    analyticAt_const.mul analyticAt_id
  have hlinear : HasDerivAt (fun z : ℂ => kapaevRotation k * z) (kapaevRotation k) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (kapaevRotation k)
  have hd : deriv (fun z : ℂ => kapaevRotation k * z) x ≠ 0 := by
    rw [hlinear.deriv]
    exact hn
  constructor
  · intro h
    have h' := h.div analyticAt_const (pow_ne_zero 2 hn)
    have hc : AnalyticAt ℂ (fun z => actualKapaevY 0 (kapaevRotation k * z)) x := by
      convert h' using 1
      funext z
      change _ = actualKapaevY k z / kapaevRotation k ^ 2
      rw [actualKapaevY_rotation k z, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]
    exact (analyticAt_comp_iff_of_deriv_ne_zero hmul hd).mp hc
  · intro h
    convert analyticAt_const.mul (h.comp hmul) using 1
    funext z
    exact actualKapaevY_rotation k z

lemma actualKapaevY_deriv_rotation (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    deriv (actualKapaevY k) x =
      kapaevRotation k ^ 3 * deriv (actualKapaevY 0) (kapaevRotation k * x) := by
  let η := kapaevRotation k
  have h := (actualKapaevY_analytic_iff 0 _).mpr ((actualKapaevRegularSet_rotation_iff k x).mp hx)
  have hc := (h.differentiableAt.hasDerivAt.comp x ((hasDerivAt_id x).const_mul η)).const_mul (η ^ 2)
  have hfun : actualKapaevY k = fun z => η ^ 2 * actualKapaevY 0 (η * z) :=
    funext (actualKapaevY_rotation k)
  have hc' : HasDerivAt (fun z => η ^ 2 * actualKapaevY 0 (η * z))
      (η ^ 3 * deriv (actualKapaevY 0) (η * x)) x := by
    apply hc.congr_deriv
    ring
  rw [hfun]
  exact hc'.deriv

/-- The constant diagonal frame acting alongside the spectral rotation. -/
def kapaevRotationFrame (k : ℤ) : Mat2 := !![kapaevRotation k, 0; 0, 1]

@[simp] lemma kapaevRotationFrame_det (k : ℤ) :
    Matrix.det (kapaevRotationFrame k) = kapaevRotation k := by
  simp [kapaevRotationFrame, Matrix.det_fin_two]

/-- The unscaled original spectral matrix carries the exact rotational
covariance of the original Lax equation. -/
theorem actualLaxA_rotation (k : ℤ) (lam x : ℂ) (hx : x ∈ actualKapaevRegularSet k) :
    actualLaxA k (kapaevRotation k ^ 2 * lam) x * kapaevRotationFrame k =
      (kapaevRotation k ^ 3) •
        (kapaevRotationFrame k * actualLaxA 0 lam (kapaevRotation k * x)) := by
  have h5 : kapaevRotation k ^ 5 = 1 := kapaevRotation_pow_five k
  have h4x : kapaevRotation k ^ 4 * (kapaevRotation k * x) = x := by
    rw [← mul_assoc, ← pow_succ, h5, one_mul]
  have hy := actualKapaevY_rotation k x
  have hd := actualKapaevY_deriv_rotation k hx
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualLaxA, kapaevRotationFrame, hy, hd]
  · ring
  · linear_combination -h4x
  · ring

/-- The deformation matrix transforms along the same actual complex
parameter with the same constant diagonal frame. -/
theorem actualLaxB_rotation (k : ℤ) (lam x : ℂ) :
    actualLaxB k (kapaevRotation k ^ 2 * lam) x * kapaevRotationFrame k =
      kapaevRotation k •
        (kapaevRotationFrame k * actualLaxB 0 lam (kapaevRotation k * x)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [actualLaxB, kapaevRotationFrame, actualKapaevY_rotation k x] <;> ring)

open PainleveSpectralActual PainleveSpectralParameter
open scoped Matrix.Norms.Elementwise

/-- The same entire fundamental matrix normalized by the identity at zero
transforms by the constant rotation frame. Its uniqueness comes from its
actual determinant-one adjugate. -/
theorem actualSpectralPsi_rotation (k : ℤ) (lam x : ℂ)
    (hx : x ∈ actualKapaevRegularSet k) :
    actualSpectralPsi k x (kapaevRotation k ^ 2 * lam) * kapaevRotationFrame k =
      kapaevRotationFrame k * actualSpectralPsi 0 (kapaevRotation k * x) lam := by
  let η := kapaevRotation k
  let D := kapaevRotationFrame k
  have h5 : η ^ 5 = 1 := kapaevRotation_pow_five k
  have h23 : η ^ 2 * η ^ 3 = 1 := by rw [← pow_add]; exact h5
  have hscale (z : ℂ) : η ^ 2 * (η ^ 3 * z) = z := by
    rw [← mul_assoc, h23, one_mul]
  let F : ℂ → Mat2 := fun z =>
    D * actualSpectralPsi 0 (η * x) (η ^ 3 * z) - actualSpectralPsi k x z * D
  have hF (z : ℂ) : HasDerivAt F (actualLaxA k z x * F z) z := by
    have hlin : HasDerivAt (fun t : ℂ => η ^ 3 * t) (η ^ 3) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (η ^ 3)
    have hcomp := (actualSpectralPsi_hasDerivAt 0 (η * x) (η ^ 3 * z)).scomp z hlin
    have hleft := mat2_hasDerivAt_mul (hasDerivAt_const z D) hcomp
    have hright := mat2_hasDerivAt_mul (actualSpectralPsi_hasDerivAt k x z)
      (hasDerivAt_const z D)
    apply (hleft.sub hright).congr_deriv
    have hA := actualLaxA_rotation k (η ^ 3 * z) x hx
    change actualLaxA k (η ^ 2 * (η ^ 3 * z)) x * D =
      η ^ 3 • (D * actualLaxA 0 (η ^ 3 * z) (η * x)) at hA
    rw [hscale] at hA
    simp only [F, Function.comp_apply, zero_mul, mul_zero, zero_add, add_zero,
      mul_sub, ← mul_assoc, hA]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc]
  have h0 : F 0 = 0 := by
    simp only [F, mul_zero, actualSpectralPsi_zero, mul_one, one_mul, sub_self]
  have h := sub_eq_zero.mp (actualSpectral_zero_initial_unique k x hF h0 (η ^ 2 * lam))
  change D * actualSpectralPsi 0 (η * x) (η ^ 3 * (η ^ 2 * lam)) =
    actualSpectralPsi k x (η ^ 2 * lam) * D at h
  rwa [← mul_assoc, mul_comm (η ^ 3) (η ^ 2), h23, one_mul, eq_comm] at h

end WP.Analysis.PainleveKapaevActual
