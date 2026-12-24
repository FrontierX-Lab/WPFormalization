import Papers.WP.Proof.Geometry.ActualCollarGeometry.CurvatureDerivativeComponents
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Geodesics

/-! The coordinate tensor recursion uses the genuine conformal
Christoffel connection of the physical inflated metric. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped BigOperators Topology

namespace WP.V5.Spectral.CollarGeometry

open WP.V5.Geometry.ConformalNormal

private def collarCartesianBasis (i : Fin 2) : ℂ :=
  if i = 0 then 1 else Complex.I

/-- The genuine frame obtained by dividing the Cartesian basis vectors
of the physical isothermal collar by its conformal factor. -/
def physicalCollarFrameVector (b ell : ℝ) (i : Fin 2) (z : ℂ) : ℂ :=
  (isothermalInflatedDensity b ell z.re)⁻¹ • collarCartesianBasis i

/-- The Christoffel bilinear form of the actual conformal metric
F²(ds²+dθ²), expressed in the same isothermal coordinates. -/
def physicalCollarChristoffel (b ell : ℝ) (z u v : ℂ) : ℂ :=
  let h (x : ℂ) := Real.log (isothermalInflatedDensity b ell x.re)
  fderiv ℝ h z u • v + fderiv ℝ h z v • u -
    (u.re*v.re+u.im*v.im) • localGradient h z

private theorem physicalCollarChristoffel_eq (b ell : ℝ) (hb : 0 < b)
    (z u v : ℂ) (hz : -(Real.pi/2) < ell*z.re ∧ ell*z.re < Real.pi/2) :
    physicalCollarChristoffel b ell z u v = isothermalLogJet b ell z.re •
      (u.re • v + v.re • u - (u.re*v.re+u.im*v.im) • (1 : ℂ)) := by
  let h (x : ℂ) := Real.log (isothermalInflatedDensity b ell x.re)
  have hd : fderiv ℝ h z = isothermalLogJet b ell z.re • Complex.reCLM :=
    ((isothermal_log_hasDerivAt b ell z.re hb hz).comp_hasFDerivAt z
      Complex.reCLM.hasFDerivAt).fderiv
  have hg : localGradient h z = isothermalLogJet b ell z.re • (1 : ℂ) := by
    simp [localGradient,hd,Complex.real_smul]
  change fderiv ℝ h z u • v + fderiv ℝ h z v • u -
    (u.re*v.re+u.im*v.im) • localGradient h z = _
  simp only [hd,hg,smul_apply,Complex.reCLM_apply,
    smul_eq_mul,mul_smul,smul_add,smul_sub]
  rw [smul_comm (u.re*v.re+u.im*v.im) (isothermalLogJet b ell z.re)]

/-- The frame turning coefficients in the curvature tensor recursion
are the actual covariant derivatives of the original normalized vectors. -/
theorem physical_collar_frame_covariantDerivative (b ell : ℝ) (hb : 0 < b) (z : ℂ)
    (hz : -(Real.pi/2) < ell*z.re ∧ ell*z.re < Real.pi/2) (i j : Fin 2) :
    fderiv ℝ (physicalCollarFrameVector b ell j) z (physicalCollarFrameVector b ell i z) +
      physicalCollarChristoffel b ell z (physicalCollarFrameVector b ell i z)
        (physicalCollarFrameVector b ell j z) =
      ∑ k : Fin 2, ((isothermalLogJet b ell z.re / isothermalInflatedDensity b ell z.re) *
        collarFrameTurning i j k) • physicalCollarFrameVector b ell k z := by
  let F := isothermalInflatedDensity b ell
  let L := isothermalLogJet b ell z.re
  have hp : 0 < F z.re := isothermal_inflated_positive b ell z.re hb
  have hDeriv : HasDerivAt (fun t => (F t)⁻¹) (-L / F z.re) z.re := by
    have h := (isothermal_inflated_hasDerivAt b ell z.re hb.ne' hz).inv hp.ne'
    convert h using 1
    change -((deriv WP.V5.Spectral.CollarInflation.profile (isothermalOldDensity ell z.re/b) *
      ((isothermalOldDensity ell z.re)^2 * Real.sin (ell*z.re))) / F z.re) / F z.re = _
    dsimp only [F] at hp ⊢
    field_simp [hp.ne']
  have hEq (e : ℂ) :
      fderiv ℝ (physicalCollarFrameVector b ell j) z e =
        ((-L / F z.re) * e.re) • collarCartesianBasis j := by
    have hd := hDeriv.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
    have h := (hd.smul_const (collarCartesianBasis j)).fderiv
    change (fderiv ℝ (fun x : ℂ => (F x.re)⁻¹ • collarCartesianBasis j) z) e = _
    simpa only [Function.comp_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,Complex.reCLM_apply,smul_eq_mul] using congrArg (fun A => A e) h
  rw [hEq,physicalCollarChristoffel_eq b ell hb _ _ _ hz,Fin.sum_univ_two]
  change _ = (L / F z.re * _) • _ + (L / F z.re * _) • _
  fin_cases i <;> fin_cases j <;>
    simp [physicalCollarFrameVector,collarCartesianBasis,collarFrameTurning,Complex.real_smul]
  all_goals
    dsimp only [F,L] at hp ⊢
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne'] <;> ring

/-- The two printed differential identities of the literal old collar
factor in its original isothermal coordinate. -/
theorem actual_isothermal_old_density_odes (ell s : ℝ)
    (hs : -(Real.pi/2) < ell*s ∧ ell*s < Real.pi/2) :
    let f := isothermalOldDensity ell
    (deriv f s)^2 = (f s)^2*((f s)^2-ell^2) ∧
    deriv (deriv f) s = 2*(f s)^3-ell^2*(f s) := by
  intro f
  have hNear : ∀ᶠ t : ℝ in 𝓝 s, -(Real.pi/2) < ell*t ∧ ell*t < Real.pi/2 :=
    ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const)).mem_nhds hs
  have hRead : deriv f =ᶠ[𝓝 s] (fun t => (f t)^2 * Real.sin (ell*t)) :=
    hNear.mono (fun t ht => (isothermal_old_hasDerivAt ell t ht).deriv)
  have hOne := (isothermal_old_hasDerivAt ell s hs).deriv
  have hTwo := ((isothermal_old_second_jet ell s hs).congr_of_eventuallyEq hRead).deriv
  have hc : Real.cos (ell*s) ≠ 0 := (Real.cos_pos_of_mem_Ioo hs).ne'
  have hCos : (f s)^2 * (Real.cos (ell*s))^2 = ell^2 := by
    dsimp only [f,isothermalOldDensity]
    field_simp
  have hSin : (f s)^2 * (Real.sin (ell*s))^2 = (f s)^2-ell^2 := by
    rw [show (Real.sin (ell*s))^2 = 1-(Real.cos (ell*s))^2 by
      linarith [Real.sin_sq_add_cos_sq (ell*s)],mul_sub,mul_one,hCos]
  change (deriv f s)^2 = (f s)^2*((f s)^2-ell^2) ∧
    deriv (deriv f) s = 2*(f s)^3-ell^2*(f s)
  constructor
  · change deriv f s = (f s)^2 * Real.sin (ell*s) at hOne
    rw [hOne,mul_pow,pow_two ((f s)^2),mul_assoc,hSin]
  · change deriv (deriv f) s = (f s)^3*(1+(Real.sin (ell*s))^2) at hTwo
    rw [hTwo,← hCos]
    have h := congrArg (fun t : ℝ => (f s)^3*t) (Real.sin_sq_add_cos_sq (ell*s))
    linear_combination h

/-- In the physical orthonormal frame the squared tensor norm is the
sum of squared components. Its bound is uniform in the original collar. -/
theorem actual_inflated_collar_curvature_tensor_norm_uniform (b : ℝ) (hb : 0 < b) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell s : ℝ, 0 < ell →
      -(Real.pi/2) < ell*s ∧ ell*s < Real.pi/2 →
      (∑ i : Fin n → Fin 2, (physicalCollarCurvatureDerivative b ell n i s)^2) ≤ C := by
  obtain ⟨K,hK,hBound⟩ := actual_inflated_collar_curvature_derivatives_uniform b hb n
  refine ⟨(Fintype.card (Fin n → Fin 2):ℝ)*K^2+1,by positivity,fun ell s hell hs => ?_⟩
  calc
    _ ≤ ∑ _ : Fin n → Fin 2, K^2 := Finset.sum_le_sum (fun i _ => by
      rw [← sq_abs (physicalCollarCurvatureDerivative b ell n i s)]
      exact (sq_le_sq₀ (abs_nonneg _) hK.le).mpr (hBound i ell s hell hs))
    _ ≤ _ := by simp

end WP.V5.Spectral.CollarGeometry
