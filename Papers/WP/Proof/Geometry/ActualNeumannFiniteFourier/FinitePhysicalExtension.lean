import Papers.WP.Proof.Geometry.ActualNeumannFiniteFourier.FiniteModeEnergy

/-! The finite Fourier trial is an actual sum of functions on H². The zero
mode is extended constantly; the other modes have the original free waist.
All traces, integer orientations, and the physical energy remain explicit. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

theorem contDiff_outerConformalCoordinate (ell R : ℝ) (hell : ell ≠ 0) :
    ContDiff ℝ 1 (outerConformalCoordinate ell R) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r => (hasDerivAt_outerConformalCoordinate ell R r hell).differentiableAt, ?_⟩
  have heq : deriv (outerConformalCoordinate ell R) = fun r => -(ell * Real.cosh r)⁻¹ :=
    funext fun r => (hasDerivAt_outerConformalCoordinate ell R r hell).deriv
  rw [heq]
  exact (continuous_conformal_density ell hell).neg

theorem physical_mode_extension_bound_including_zero (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (k : ℤ) (c : ℂ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (htrace : u (outerStripConformalLength ell R) = c) :
    physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (complexFreeMode (2 * Real.pi * |(k : ℝ)|) (collarConformalCoordinate ell R) c ∘
        collarConformalCoordinate ell) ≤
      2 * physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) R (R + 1)
        (u ∘ outerConformalCoordinate ell R) := by
  by_cases hk : k = 0
  · subst k
    rw [physicalModeEnergy_inner ell _ R hell.ne' _ (contDiff_complexFreeMode _ _ _),
      complexFreeMode_energy]
    simp only [Int.cast_zero, abs_zero, mul_zero, Real.tanh_zero, zero_mul]
    have hn : 0 ≤ physicalModeEnergy ell 0 R (R + 1)
        (u ∘ outerConformalCoordinate ell R) := by
      unfold physicalModeEnergy
      apply intervalIntegral.integral_nonneg (by linarith)
      intro r _
      positivity
    linarith
  · exact physical_mode_extension_bound ell R hell hR hsmall k hk c u hu htrace

def inwardFourierProfiles (ell R : ℝ) (c : ℤ → ℂ) (k : ℤ) : ℝ → ℂ :=
  complexFreeMode (2 * Real.pi * |(k : ℝ)|) (collarConformalCoordinate ell R) (c k) ∘
    collarConformalCoordinate ell

def outwardFourierProfiles (ell R : ℝ) (u : ℤ → ℝ → ℂ) (k : ℤ) : ℝ → ℂ :=
  u k ∘ outerConformalCoordinate ell R

theorem contDiff_inwardFourierProfiles (ell R : ℝ) (hell : ell ≠ 0)
    (c : ℤ → ℂ) (k : ℤ) : ContDiff ℝ 1 (inwardFourierProfiles ell R c k) :=
  (contDiff_complexFreeMode _ _ _).comp (contDiff_collarConformalCoordinate ell hell)

theorem inwardFourierProfiles_matching_trace (ell R : ℝ) (c : ℤ → ℂ) (k : ℤ) :
    inwardFourierProfiles ell R c k R = c k :=
  complexFreeMode_outer_value _ _ _

theorem inwardFourierProfiles_zero (ell R : ℝ) (c : ℤ → ℂ) :
    inwardFourierProfiles ell R c 0 = fun _ => c 0 := by
  funext r
  simp [inwardFourierProfiles, complexFreeMode, freeModeProfile]

theorem finite_physical_extension_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (s : Finset ℤ) (c : ℤ → ℂ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k))
    (htrace : ∀ k ∈ s, u k (outerStripConformalLength ell R) = c k) :
    physicalCylinderEnergy ell 0 R (finiteCylinderModes s (inwardFourierProfiles ell R c)) ≤
      2 * physicalCylinderEnergy ell R (R + 1)
        (finiteCylinderModes s (outwardFourierProfiles ell R u)) := by
  rw [finite_modes_physical_energy s _
      (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' c k),
    finite_modes_physical_energy s (outwardFourierProfiles ell R u) (fun k hk =>
      (hu k hk).comp (contDiff_outerConformalCoordinate ell R hell.ne')), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact physical_mode_extension_bound_including_zero ell R hell hR hsmall k (c k)
    (u k) (hu k hk) (htrace k hk)

def actualFiniteModesPlane (ell : ℝ) (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ := ∑ k ∈ s, actualModePlane ell k (u k) p

theorem actualFiniteModesPlane_contDiffOn (ell : ℝ) (s : Finset ℤ)
    (u : ℤ → ℝ → ℂ) (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k)) :
    ContDiffOn ℝ 1 (actualFiniteModesPlane ell s u) {p | 0 < p.2} := by
  exact ContDiffOn.sum (fun k hk => actualModePlane_contDiffOn ell k (u k) (hu k hk))

theorem actualFiniteModesPlane_fermi (ell : ℝ) (hell : ell ≠ 0)
    (s : Finset ℤ) (u : ℤ → ℝ → ℂ) (p : ℝ × ℝ) :
    actualFiniteModesPlane ell s u (fermiPlane ell p) = finiteCylinderModes s u p := by
  unfold actualFiniteModesPlane finiteCylinderModes
  apply Finset.sum_congr rfl
  intro k _
  exact actualModePlane_fermi ell hell k (u k) p

theorem actualFiniteModesPlane_energy (ell lo hi : ℝ) (hell : ell ≠ 0)
    (s : Finset ℤ) (u : ℤ → ℝ → ℂ) (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k)) :
    actualModeJacobianEnergy ell lo hi (actualFiniteModesPlane ell s u) =
      ∑ k ∈ s, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) lo hi (u k) := by
  rw [actualModeJacobianEnergy_eq_physical ell lo hi hell _
    (actualFiniteModesPlane_contDiffOn ell s u hu)]
  have heq : (fun p => actualFiniteModesPlane ell s u (fermiPlane ell p)) =
      finiteCylinderModes s u := funext (actualFiniteModesPlane_fermi ell hell s u)
  rw [heq, finite_modes_physical_energy s u hu]

/-- The complete finite-mode local H² comparison, with the zero mode retained.
It has no assumed orthogonality or desired surface-to-star comparison field. -/
theorem actual_finite_fourier_extension_bound (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (s : Finset ℤ) (c : ℤ → ℂ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k))
    (htrace : ∀ k ∈ s, u k (outerStripConformalLength ell R) = c k) :
    actualModeJacobianEnergy ell 0 R
      (actualFiniteModesPlane ell s (inwardFourierProfiles ell R c)) ≤
      2 * actualModeJacobianEnergy ell R (R + 1)
        (actualFiniteModesPlane ell s (outwardFourierProfiles ell R u)) := by
  rw [actualFiniteModesPlane_energy ell 0 R hell.ne' s _
      (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' c k),
    actualFiniteModesPlane_energy ell R (R + 1) hell.ne' s (outwardFourierProfiles ell R u)
      (fun k hk => (hu k hk).comp (contDiff_outerConformalCoordinate ell R hell.ne')),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact physical_mode_extension_bound_including_zero ell R hell hR hsmall k (c k)
    (u k) (hu k hk) (htrace k hk)

end WP.V5.Stage1.FermiCollar
