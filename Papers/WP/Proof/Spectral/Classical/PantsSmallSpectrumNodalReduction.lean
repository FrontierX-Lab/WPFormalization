import Papers.WP.Proof.Spectral.Classical.ActualSmallSpectrumSign
import Papers.WP.Proof.Spectral.Classical.PantsBottomEigenvalue

/-! Reduction of the exact pants small-spectrum bound to the real nodal assertion. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.OperatorFormCore

/-- Excluding sign changes for real low eigenfunctions on the original pants
is sufficient for the full complex bound, including the threshold. -/
theorem pants_small_spectrum_bound_of_no_sign_change
    (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hd : DiscreteTopology l.group) (hf : IsCancelSMul l.group ℍ) :
    let := hd
    let := hf
    ∀ (hGraph : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)),
      Nonempty (OrbitSurface Gamma ≃ₜ PantsInterior) →
      (∀ (lam : ℝ), lam ≤ 1 / 4 →
        ∀ (v : ActualPDE.Surface l.group → ℂ), ActualPDE.IsEigenSection l.group lam v →
        (∀ p, (v p).im = 0) → ¬ ((∃ p, 0 < (v p).re) ∧ (∃ p, (v p).re < 0))) →
      extendedDimension (⨆ lam : {r : ℝ // r ≤ 1 / 4},
        eigenspace (ActualOperator.laplacian l.group hGraph) lam.val) ≤ 1 := by
  dsimp only
  intro hGraph hPants hNoSign
  let : DiscreteTopology l.group := hd
  let : IsCancelSMul l.group ℍ := hf
  let A := ActualOperator.laplacian l.group hGraph
  let μ := sInf (realSpectrum A)
  change extendedDimension (⨆ lam : {r : ℝ // r ≤ 1 / 4}, eigenspace A lam.val) ≤ 1
  by_cases hEig : ∃ lam : ℝ, lam ≤ 1 / 4 ∧ IsEigenvalue A lam
  · obtain ⟨lam, hLam, hLamEig⟩ := hEig
    obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLamEig
    let : Nontrivial (ActualOperator.H l.group) := ⟨⟨v, 0, hv⟩⟩
    have hLeast : IsLeast (realSpectrum A) μ := nonnegative_realSpectrum_isLeast A
      (ActualOperator.laplacian_selfAdjoint l.group hGraph)
      (ActualOperator.actual_laplacian_closed l.group hGraph)
      (ActualOperator.laplacian_nonnegative l.group hGraph)
    have hLe := hLeast.2 (isEigenvalue_mem_realSpectrum A hLamEig)
    have hBottom : IsEigenvalue A μ := by
      by_cases hLt : μ < 1 / 4
      · exact pants_bottom_eigenvalue Gamma l hd hf hGraph hPants hLt
      · have hEq : μ = lam := le_antisymm hLe (hLam.trans (le_of_not_gt hLt))
        rwa [hEq]
    obtain ⟨u, hu, hPos, hNorm, _⟩ :=
      WP.V5.Spectral.PositiveGround.actual_positive_ground_of_bottom_eigenvalue
        l.group hGraph hBottom
    have hNe : hu.1.2.toLp u ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hNorm
      exact zero_ne_one hNorm
    exact actual_small_spectrum_dimension_le_one_of_no_sign_change l.group hGraph hu
      (fun p => (hPos p).1) (fun p => (hPos p).2) hNe hNoSign
  · have hBot : (⨆ lam : {r : ℝ // r ≤ 1 / 4}, eigenspace A lam.val) = ⊥ := by
      apply eq_bot_iff.mpr
      refine iSup_le fun lam => ?_
      have he : eigenspace A lam.val = ⊥ := by
        by_contra h
        exact hEig ⟨lam.val, lam.property, h⟩
      rw [he]
    rw [hBot, extendedDimension_bot]
    exact zero_le

end WP.V5.Spectral.Classical
