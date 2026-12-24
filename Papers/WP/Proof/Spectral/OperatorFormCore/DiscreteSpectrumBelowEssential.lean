import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A nonzero eigenvector precludes a bounded two-sided inverse at its real
parameter on the original partial operator domain. -/
theorem isEigenvalue_mem_realSpectrum (A : H →ₗ.[ℂ] H) {value : ℝ}
    (hEigen : IsEigenvalue A value) : value ∈ realSpectrum A := by
  intro hRes
  obtain ⟨R, _, hLeft⟩ := hRes
  apply hEigen
  apply eq_bot_iff.mpr
  intro f hF
  obtain ⟨hf, he⟩ := (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff A value f).mp hF
  have h := hLeft ⟨f, hf⟩
  change R (A ⟨f, hf⟩ - (value : ℂ) • f) = f at h
  rw [he, sub_self, map_zero] at h
  rw [Submodule.mem_bot]
  exact h.symm

/-- A spectral value outside the essential spectrum has exactly the isolated
finite-multiplicity eigenvalue structure used by the original definition. -/
theorem mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue
    (A : H →ₗ.[ℂ] H) {value : ℝ} (hOutside : value ∉ essentialRealSpectrum A) :
    value ∈ realSpectrum A ↔ IsIsolatedFiniteMultiplicityEigenvalue A value := by
  constructor
  · intro hSpectrum
    by_contra hNot
    exact hOutside ⟨hSpectrum, hNot⟩
  · exact fun he => isEigenvalue_mem_realSpectrum A he.1

/-- Once the actual essential threshold is determined, every lower real
spectral point is an eigenvalue of the same operator. -/
theorem mem_realSpectrum_iff_isEigenvalue_below_essential
    (A : H →ₗ.[ℂ] H) {threshold value : ℝ}
    (hThreshold : essentialRealSpectrum A = Ici threshold) (hValue : value < threshold) :
    value ∈ realSpectrum A ↔ IsEigenvalue A value := by
  have hOutside : value ∉ essentialRealSpectrum A := by
    rw [hThreshold]
    exact not_le_of_gt hValue
  exact ⟨fun h => ((mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue A hOutside).1 h).1,
    isEigenvalue_mem_realSpectrum A⟩

end WP.V5.Task2.CriticalMoving.PartialSpectral
