import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.PhysicalFermiInverse

/-! The inverse differential is proved from the actual inverse map. The
physical weak-gradient density transforms by the SAME genuine Fermi Jacobian;
this algebra has no assumed weak-coordinate or energy dictionary. -/

noncomputable section

open Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def coordinateCotangent (a b : ℂ) : Plane →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

theorem coordinateCotangent_apply (a b : ℂ) (p : Plane) :
    coordinateCotangent a b p = p.1 • a + p.2 • b := rfl

theorem physicalFermiInverse_derivative_comp (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    (fderiv ℝ (physicalFermiInverse ell) (fermiPlane ell p)).comp (fermiPlaneFDeriv ell p) =
      ContinuousLinearMap.id ℝ Plane := by
  have hp : fermiPlane ell p ∈ upperPlane := (fermiPoint p.1 (ell * p.2)).im_pos
  have hdiff := ((contDiffOn_physicalFermiInverse ell).differentiableOn
    (by norm_num)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
  have hcomp := hdiff.hasFDerivAt.comp p (hasFDerivAt_fermiPlane ell p)
  have hfun : physicalFermiInverse ell ∘ fermiPlane ell = id :=
    funext (physicalFermiInverse_fermiPlane ell hell)
  rw [hfun] at hcomp
  exact hcomp.unique (hasFDerivAt_id p)

theorem physicalFermiInverse_derivative_radial (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    fderiv ℝ (physicalFermiInverse ell) (fermiPlane ell p) (fermiRadialVector ell p) =
      (1, 0) := by
  have hm : fermiPlaneFDeriv ell p (1, 0) = fermiRadialVector ell p := by
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h := congrArg (fun L : Plane →L[ℝ] Plane => L (1, 0))
    (physicalFermiInverse_derivative_comp ell hell p)
  simpa only [ContinuousLinearMap.comp_apply, hm, ContinuousLinearMap.id_apply] using h

theorem physicalFermiInverse_derivative_angular (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    fderiv ℝ (physicalFermiInverse ell) (fermiPlane ell p) (fermiAngularVector ell p) =
      (0, 1) := by
  have hm : fermiPlaneFDeriv ell p (0, 1) = fermiAngularVector ell p := by
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h := congrArg (fun L : Plane →L[ℝ] Plane => L (0, 1))
    (physicalFermiInverse_derivative_comp ell hell p)
  simpa only [ContinuousLinearMap.comp_apply, hm, ContinuousLinearMap.id_apply] using h

def fermiWeakGradientX (ell : ℝ) (gx gy : Plane → ℂ) (p : Plane) : ℂ :=
  coordinateCotangent (gx (physicalFermiInverse ell p)) (gy (physicalFermiInverse ell p))
    (fderiv ℝ (physicalFermiInverse ell) p (1, 0))

def fermiWeakGradientY (ell : ℝ) (gx gy : Plane → ℂ) (p : Plane) : ℂ :=
  coordinateCotangent (gx (physicalFermiInverse ell p)) (gy (physicalFermiInverse ell p))
    (fderiv ℝ (physicalFermiInverse ell) p (0, 1))

/-- The actual inverse differential transports ANY complex weak covector
with exactly the already constructed physical Jacobian and no half factor. -/
theorem actual_inverse_weak_cotangent_energy (ell : ℝ) (hell : ell ≠ 0)
    (gx gy : Plane → ℂ) (p : Plane) :
    cylinderWeakPhysicalDensity ell gx gy p = physicalFermiJacobian ell p *
      (‖fermiWeakGradientX ell gx gy (fermiPlane ell p)‖ ^ 2 +
        ‖fermiWeakGradientY ell gx gy (fermiPlane ell p)‖ ^ 2) := by
  let A := coordinateCotangent (gx p) (gy p)
  let B := A.comp (fderiv ℝ (physicalFermiInverse ell) (fermiPlane ell p))
  have hr : B (fermiRadialVector ell p) = gx p := by
    dsimp only [B, ContinuousLinearMap.comp_apply]
    rw [physicalFermiInverse_derivative_radial ell hell p]
    simp [A, coordinateCotangent_apply]
  have ht : B (fermiAngularVector ell p) = gy p := by
    dsimp only [B, ContinuousLinearMap.comp_apply]
    rw [physicalFermiInverse_derivative_angular ell hell p]
    simp [A, coordinateCotangent_apply]
  have h := actual_complex_fermi_cotangent_energy B ell hell p
  rw [hr, ht] at h
  unfold cylinderWeakPhysicalDensity
  convert h using 1
  simp only [fermiWeakGradientX, fermiWeakGradientY, physicalFermiInverse_fermiPlane ell hell,
      B, A, ContinuousLinearMap.comp_apply]

end WP.V5.Stage1.FermiCollar
