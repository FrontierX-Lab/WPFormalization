import Papers.WP.Proof.Geometry.ActualCollarGeometry.PhysicalCurvature

/-! Derivatives of the actual modified collar in its physical isothermal
coordinate. The two bounded transition variables close under differentiation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped Topology

namespace WP.V5.Spectral.CollarGeometry

open WP.V5.Spectral.CollarInflation

/-- The actual two compact variables of the original transition profile. -/
def collarProfilePoint (b ell s : ℝ) : ℝ × ℝ :=
  (isothermalOldDensity ell s / b, Real.sin (ell*s))

/-- Derivative of the actual profile path with respect to the isothermal
coordinate. Its right side uses only the bounded profile variables. -/
def collarProfileVelocity (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (b*p.1^2*p.2, b*p.1*(1-p.2^2))

lemma collarProfileVelocity_smooth (b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (collarProfileVelocity b) := by
  unfold collarProfileVelocity
  fun_prop

theorem collar_profile_point_hasDerivAt (b ell s : ℝ) (hb : b ≠ 0)
    (hs : -(Real.pi/2) < ell*s ∧ ell*s < Real.pi/2) :
    HasDerivAt (collarProfilePoint b ell)
      (collarProfileVelocity b (collarProfilePoint b ell s)) s := by
  have hcos : Real.cos (ell*s) ≠ 0 := (Real.cos_pos_of_mem_Ioo hs).ne'
  have hFirst := (isothermal_old_hasDerivAt ell s hs).div_const b
  have hSecond := (Real.hasDerivAt_sin (ell*s)).comp s
    (by simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul ell)
  have hFirstValue : (isothermalOldDensity ell s)^2*Real.sin (ell*s)/b =
      b*(isothermalOldDensity ell s/b)^2*Real.sin (ell*s) := by
    field_simp
  have hSecondValue : Real.cos (ell*s)*ell =
      b*(isothermalOldDensity ell s/b)*(1-(Real.sin (ell*s))^2) := by
    rw [show 1-(Real.sin (ell*s))^2 = (Real.cos (ell*s))^2 by
      nlinarith [Real.sin_sq_add_cos_sq (ell*s)]]
    unfold isothermalOldDensity
    field_simp
  rw [hFirstValue] at hFirst
  rw [hSecondValue] at hSecond
  exact hFirst.prodMk hSecond

lemma profileCurvature_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => profileCurvature p.1 p.2) := by
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => profile p.1) :=
    profile_smooth.comp contDiff_fst
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv profile p.1) :=
    profile_deriv_smooth.comp contDiff_fst
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (deriv profile) p.1) :=
    profile_second_deriv_smooth.comp contDiff_fst
  have hne (k : ℕ) (p : ℝ × ℝ) : profile p.1 ^ k ≠ 0 :=
    pow_ne_zero _ (profile_positive p.1).ne'
  have hone : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => (1 : ℝ)) := contDiff_const
  unfold profileCurvature
  exact (((((contDiff_fst.pow 3).mul
      (hone.add (contDiff_snd.pow 2))).mul h₁).div (hH.pow 3) (hne 3)).neg.sub
    ((((contDiff_fst.pow 4).mul (contDiff_snd.pow 2)).mul h₂).div (hH.pow 3) (hne 3))).add
    ((((contDiff_fst.pow 4).mul (contDiff_snd.pow 2)).mul (h₁.pow 2)).div (hH.pow 4) (hne 4))

/-- One derivative along the original finite two-variable profile. -/
def profileIsothermalDerivative (b : ℝ) (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (collarProfileVelocity b p)

lemma profileIsothermalDerivative_smooth (b : ℝ) (F : (ℝ × ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (profileIsothermalDerivative b F) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p (collarProfileVelocity b p))
  exact (hF.fderiv_right (by simp)).clm_apply (collarProfileVelocity_smooth b)

theorem actual_profile_isothermal_derivative (b ell s : ℝ) (hb : b ≠ 0)
    (hs : -(Real.pi/2) < ell*s ∧ ell*s < Real.pi/2) (F : (ℝ × ℝ) → ℝ)
    (hF : DifferentiableAt ℝ F (collarProfilePoint b ell s)) :
    HasDerivAt (fun x => F (collarProfilePoint b ell x))
      (profileIsothermalDerivative b F (collarProfilePoint b ell s)) s :=
  hF.hasFDerivAt.comp_hasDerivAt s (collar_profile_point_hasDerivAt b ell s hb hs)

/-- The angular connection rate in the physical orthonormal frame. -/
def profileOrthogonalConnection (p : ℝ × ℝ) : ℝ :=
  p.1^2*p.2*deriv profile p.1/(profile p.1)^2

lemma profileOrthogonalConnection_smooth :
    ContDiff ℝ (⊤ : ℕ∞) profileOrthogonalConnection := by
  unfold profileOrthogonalConnection
  exact (((contDiff_fst.pow 2).mul contDiff_snd).mul
      (profile_deriv_smooth.comp contDiff_fst)).div ((profile_smooth.comp contDiff_fst).pow 2)
      (fun p => pow_ne_zero _ (profile_positive p.1).ne')

theorem actual_collar_frame_connection (b ell s : ℝ) (hb : 0 < b) :
    isothermalLogJet b ell s / isothermalInflatedDensity b ell s =
      profileOrthogonalConnection (collarProfilePoint b ell s) := by
  have hprof := (profile_positive (isothermalOldDensity ell s/b)).ne'
  unfold isothermalLogJet isothermalInflatedDensity inflatedDensity
    profileOrthogonalConnection collarProfilePoint
  dsimp only
  field_simp [hb.ne',hprof]

end WP.V5.Spectral.CollarGeometry
