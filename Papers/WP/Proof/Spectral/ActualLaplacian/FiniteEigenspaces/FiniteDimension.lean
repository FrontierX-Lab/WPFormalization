import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.UniformTailMass
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CompactRestriction
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The original finite-area eigenspaces are finite-dimensional at every real
spectral parameter, using compact restriction and the physical cusp bounds. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- For a fixed eigenvalue, restriction to a suitable original compact subset
has a bounded inverse on its image in the original eigenspace. -/
theorem exists_compact_restriction_controls_eigenspace
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) (β : ℝ) :
    ∃ K : Set (ActualPDE.Surface Γ), IsCompact K ∧
      ∀ u ∈ eigenspace (laplacian Γ hC) β,
        ‖u‖ ≤ 2 * ‖quotientL2Restrict Γ K u‖ := by
  obtain ⟨K, hK, hTail⟩ := exists_compact_eigensection_tail_mass_le Γ β
  refine ⟨K, hK, ?_⟩
  intro u hu
  have huPDE : u ∈ ActualPDE.eigenL2Vectors Γ β :=
    (eigenspace_carrier_eq_pde Γ hC β) ▸ hu
  obtain ⟨f, hf, hRep⟩ := huPDE
  have hI : Integrable (fun p => ‖f p‖ ^ 2) (ActualPDE.surfaceArea Γ) :=
    (memLp_two_iff_integrable_sq_norm hf.1.2.aestronglyMeasurable).mp hf.1.2
  have hSplit := integral_add_compl hK.isClosed.measurableSet hI
  have hTail' := (hTail f hf).trans_eq (by rw [hRep])
  have hN := complexLp_norm_sq_eq_integral hf.1.2
  rw [hRep] at hN
  have hRestriction : ‖quotientL2Restrict Γ K u‖ ^ 2 =
      ∫ p in K, ‖f p‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
    rw [← hRep, quotientL2Restrict_toLp Γ K hf.1.2, complexLp_norm_sq_eq_integral]
  have hHalf : (1 / 2) * ‖u‖ ^ 2 ≤ ‖quotientL2Restrict Γ K u‖ ^ 2 := by
    rw [← hRestriction, ← hN] at hSplit
    linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖quotientL2Restrict Γ K u‖)).mp
  nlinarith [sq_nonneg ‖quotientL2Restrict Γ K u‖]

/-- A genuine proof of finite multiplicity for the actual original Laplacian.
This includes embedded eigenvalues and the continuous threshold. -/
theorem finite_dimensional_actual_eigenspace
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) (β : ℝ) :
    FiniteDimensional ℂ (eigenspace (laplacian Γ hC) β) := by
  let A := laplacian Γ hC
  let V := eigenspace A β
  obtain ⟨K, hK, hNorm⟩ := exists_compact_restriction_controls_eigenspace Γ hC β
  let R := (quotientL2Restrict Γ K).comp V.subtypeL
  have hAnti : AntilipschitzWith 2 R := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hNorm (u.val - v.val) (V.sub_mem u.property v.property)
  let C : ℝ := 1 + |β|
  have hC' : 0 ≤ C := by positivity
  have hRel := totallyBounded_quotient_restricted_laplacian_domain Γ hC K hK C hC'
  let B := closedBall (0 : V) 1
  have hImage : TotallyBounded (R '' B) := by
    refine hRel.subset ?_
    rintro _ ⟨u, hu, rfl⟩
    have huN : ‖u.val‖ ≤ 1 := by
      change ‖u‖ ≤ 1
      simpa only [B, mem_closedBall, dist_zero_right] using hu
    obtain ⟨huD, huA⟩ :=
      (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff A β u.val).mp u.property
    have hAu : ‖A ⟨u.val, huD⟩‖ ≤ C := by
      rw [huA, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |β| * ‖u.val‖ ≤ |β| * 1 := mul_le_mul_of_nonneg_left huN (abs_nonneg _)
        _ ≤ C := by simp [C]
    exact ⟨⟨u.val, huD⟩, ⟨huN.trans (le_add_of_nonneg_right (abs_nonneg β)), hAu⟩, rfl⟩
  have hB : TotallyBounded B :=
    (totallyBounded_image_iff (hAnti.isUniformInducing R.uniformContinuous)).mp hImage
  exact FiniteDimensional.of_totallyBounded_nhds_zero ℂ (closedBall_mem_nhds 0 zero_lt_one) hB

end WP.V5.Task2.CriticalMoving.ActualOperator
