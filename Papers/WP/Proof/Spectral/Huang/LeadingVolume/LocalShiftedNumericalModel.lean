import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolume
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Intersection.Uniqueness

/-! The original shifted ratio and its canonical coefficients are determined
by the unique numerical intersection family. -/
noncomputable section
universe u v u' v'
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof Finset

def localShiftedNumericalRatio (P : PsiTheory)
    (n H z ℓ : ℕ) (x : Fin ℓ → ℝ) (g : ℕ) : ℝ :=
  boundaryVolumeModel P (g - H) (z + ℓ) (carrierBoundaryLengths z x) / volumeModel P g n

theorem localShiftedRatio_eq_numerical {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n H z ℓ : ℕ) (x : Fin ℓ → ℝ) (g : ℕ) (hg : 2 ≤ g - H)
    (hx : ∀ i, 0 ≤ x i) :
    localShiftedRatio G n H z ℓ x g = localShiftedNumericalRatio P n H z ℓ x g := by
  have hL : ∀ i, 0 ≤ carrierBoundaryLengths z x i := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [carrierBoundaryLengths]
    · intro j
      simpa [carrierBoundaryLengths] using hx j
  have hStableP : Stable (g - H) (z + ℓ) := by unfold Stable; omega
  have hStableN : Stable g n := by unfold Stable; omega
  unfold localShiftedRatio localShiftedNumericalRatio
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hStableP hL,
    Geometry.cuspVolume_eq_volumeModel P G _ _ hStableN]

theorem localShiftedCoefficient_eq_numerical {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (n H δ z ℓ : ℕ) (x : Fin ℓ → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    localShiftedCoefficient G n H δ z ℓ x =
      WP.HigherOrder.inverseLimitCoefficient
        (fun i => (8*Real.pi^2)^δ*((i+H+3:ℕ):ℝ)^δ *
          localShiftedNumericalRatio P n H z ℓ x (i+H+3))
        (fun i => ((i+H+3:ℕ):ℝ)) := by
  unfold localShiftedCoefficient
  have h (i : ℕ) : localShiftedRatio G n H z ℓ x (i+H+3) =
      localShiftedNumericalRatio P n H z ℓ x (i+H+3) :=
    localShiftedRatio_eq_numerical G n H z ℓ x _ (by omega) hx
  simp_rw [h]

/-- No two supplied WP realizations can give different original canonical
coefficients on the physical nonnegative length domain. -/
theorem localShiftedCoefficient_realization_independent {P Q : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (G' : WeilPeterssonGeometry.{u', v'} Q)
    (n H δ z ℓ : ℕ) (x : Fin ℓ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    localShiftedCoefficient G n H δ z ℓ x = localShiftedCoefficient G' n H δ z ℓ x := by
  rw [localShiftedCoefficient_eq_numerical G _ _ _ _ _ _ hx,
    localShiftedCoefficient_eq_numerical G' _ _ _ _ _ _ hx,PsiTheory.eq_of_unique P Q]

end WP.V5.Spectral.LeadingPantsVolumeProof
