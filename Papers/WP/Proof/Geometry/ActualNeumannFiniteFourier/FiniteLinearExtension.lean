import Papers.WP.Proof.Geometry.ActualNeumannFiniteFourier.FinitePhysicalExtension

/-! The local finite-mode extension is a complex linear map into genuine H²
functions. It preserves the complete finite boundary trace and has zero
normal derivative at the waist. No dimension or global gluing is assumed. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def finiteInwardExtension (ell R : ℝ) (s : Finset ℤ) :
    (ℤ → ℂ) →ₗ[ℂ] ((ℝ × ℝ) → ℂ) where
  toFun c := actualFiniteModesPlane ell s (inwardFourierProfiles ell R c)
  map_add' c d := by
    funext p
    unfold actualFiniteModesPlane actualModePlane inwardFourierProfiles complexFreeMode
    dsimp only [Function.comp_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  map_smul' z c := by
    funext p
    unfold actualFiniteModesPlane actualModePlane inwardFourierProfiles complexFreeMode
    dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [RingHom.id_apply]
    ring

theorem finiteInwardExtension_contDiffOn (ell R : ℝ) (hell : ell ≠ 0)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    ContDiffOn ℝ 1 (finiteInwardExtension ell R s c) {p | 0 < p.2} :=
  actualFiniteModesPlane_contDiffOn ell s _
    (fun k _ => contDiff_inwardFourierProfiles ell R hell c k)

theorem finiteInwardExtension_trace (ell R : ℝ) (hell : ell ≠ 0)
    (s : Finset ℤ) (c : ℤ → ℂ) (theta : ℝ) :
    finiteInwardExtension ell R s c (fermiPlane ell (R, theta)) =
      ∑ k ∈ s, c k * circleMode k theta := by
  change actualFiniteModesPlane ell s _ (fermiPlane ell (R, theta)) = _
  rw [actualFiniteModesPlane_fermi ell hell]
  unfold finiteCylinderModes cylinderMode
  apply Finset.sum_congr rfl
  intro k _
  rw [inwardFourierProfiles_matching_trace]

theorem inwardFourierProfiles_free_waist (ell R : ℝ) (hell : ell ≠ 0)
    (c : ℤ → ℂ) (k : ℤ) : deriv (inwardFourierProfiles ell R c k) 0 = 0 := by
  have h := (((contDiff_complexFreeMode
    (2 * Real.pi * |(k : ℝ)|) (collarConformalCoordinate ell R) (c k)).differentiable
      (by norm_num)) (collarConformalCoordinate ell 0)).hasDerivAt.scomp 0
        (hasDerivAt_collarConformalCoordinate ell 0 hell)
  change HasDerivAt (inwardFourierProfiles ell R c k)
    ((ell * Real.cosh 0)⁻¹ • deriv
      (complexFreeMode (2 * Real.pi * |(k : ℝ)|) (collarConformalCoordinate ell R) (c k))
        (collarConformalCoordinate ell 0)) 0 at h
  rw [h.deriv]
  simp only [collarConformalCoordinate, intervalIntegral.integral_same,
    complexFreeMode_free_waist, smul_zero]

theorem finiteInwardExtension_free_waist (ell R : ℝ) (hell : ell ≠ 0)
    (s : Finset ℤ) (c : ℤ → ℂ) (theta : ℝ) :
    deriv (fun r => finiteInwardExtension ell R s c (fermiPlane ell (r, theta))) 0 = 0 := by
  have heq : (fun r => finiteInwardExtension ell R s c (fermiPlane ell (r, theta))) =
      fun r => finiteCylinderModes s (inwardFourierProfiles ell R c) (r, theta) := by
    funext r
    exact actualFiniteModesPlane_fermi ell hell s _ (r, theta)
  rw [heq, finiteCylinderModes_radial_derivative s _
    (fun k _ => contDiff_inwardFourierProfiles ell R hell c k)]
  apply Finset.sum_eq_zero
  intro k _
  rw [inwardFourierProfiles_free_waist ell R hell, zero_mul]

/-- The actual physical longitudinal coordinate has period one, so this
trial respects the cyclic collar identification. -/
theorem finiteInwardExtension_period_one (ell R : ℝ) (hell : ell ≠ 0)
    (s : Finset ℤ) (c : ℤ → ℂ) (r theta : ℝ) :
    finiteInwardExtension ell R s c (fermiPlane ell (r, theta + 1)) =
      finiteInwardExtension ell R s c (fermiPlane ell (r, theta)) := by
  change actualFiniteModesPlane ell s _ (fermiPlane ell (r, theta + 1)) =
    actualFiniteModesPlane ell s _ (fermiPlane ell (r, theta))
  rw [actualFiniteModesPlane_fermi ell hell, actualFiniteModesPlane_fermi ell hell]
  unfold finiteCylinderModes cylinderMode
  apply Finset.sum_congr rfl
  intro k _
  rw [circleMode_periodic k theta]

/-- The actual complex-linear finite trial, its original full trace, and its
free-waist Neumann condition coexist with the genuine energy comparison. -/
theorem finiteInwardExtension_energy (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (s : Finset ℤ) (c : ℤ → ℂ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k))
    (htrace : ∀ k ∈ s, u k (outerStripConformalLength ell R) = c k) :
    actualModeJacobianEnergy ell 0 R (finiteInwardExtension ell R s c) ≤
      2 * actualModeJacobianEnergy ell R (R + 1)
        (actualFiniteModesPlane ell s (outwardFourierProfiles ell R u)) :=
  actual_finite_fourier_extension_bound ell R hell hR hsmall s c u hu htrace

end WP.V5.Stage1.FermiCollar
