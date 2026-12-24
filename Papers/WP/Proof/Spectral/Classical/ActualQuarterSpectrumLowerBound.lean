import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyPairing
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area
import Papers.WP.Proof.Spectral.OperatorFormCore.RealSpectrumReciprocal
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges

/-! Quarter coercivity on original compact tests extends to the actual graph and real spectrum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.OperatorFormCore

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
-- Match the actual compact-core energy representations through quotient closures.
/-- A compact-test coercivity bound persists on the original closed graph. -/
theorem actual_closed_differentialGraph_form_quarter_of_compact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hCompact : ∀ (u : ActualPDE.Surface Γ → ℂ)
      (hu : ActualPDE.IsSmoothSquareIntegrable Γ u), HasCompactSupport u →
      (1 / 4 : ℝ) * (∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        ∫ x, complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp)) x ∂OrbitSurface.area Γ) :
    ∀ p ∈ ActualOperator.closedDifferentialGraph Γ,
      (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re := by
  let D : Set (ActualOperator.H Γ × ActualOperator.H Γ) := {p |
    (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re}
  have hD : IsClosed D := by
    apply isClosed_le
    · fun_prop
    · exact Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  have hCore : (ActualOperator.compactCoreGraph Γ : Set _) ⊆ D := by
    intro p hp
    obtain ⟨f, v, hf, hv, hfK, hEq, hp₁, hp₂⟩ :=
      (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ p).mp hp
    obtain ⟨e, _, _, _, he, hePair⟩ :=
      ActualOperator.exists_compactCore_energy_density_eq_inner Γ p hf hv hfK hEq hp₁ hp₂
    let hf₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet :=
      hf.1.of_le (by simp)
    have hEnergy : complexSurfaceGradientDensity Γ f hf₁ = e := by
      funext x
      obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
      rw [he z, complexSurfaceGradientDensity_projection]
    have h := hCompact f hf hfK
    change (1 / 4 : ℝ) * (∫ x, ‖f x‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ x, complexSurfaceGradientDensity Γ f hf₁ x ∂OrbitSurface.area Γ at h
    change (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re
    have hm : ‖hf.2.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂OrbitSurface.area Γ :=
      ActualOperator.complexLp_norm_sq_eq_integral hf.2
    rw [hEnergy, hePair, ← hm, hp₁] at h
    exact h
  exact closure_minimal hCore hD

set_option maxHeartbeats 1000000 in
-- The original graph and resolvent retain the full quotient instance arguments.
/-- The actual complete Laplacian has no real spectral point below the
quarter coercivity bound proved on its original compact-smooth graph core. -/
theorem actual_laplacian_realSpectrum_subset_quarter_of_compact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hCompact : ∀ (u : ActualPDE.Surface Γ → ℂ)
      (hu : ActualPDE.IsSmoothSquareIntegrable Γ u), HasCompactSupport u →
      (1 / 4 : ℝ) * (∫ x, ‖u x‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        ∫ x, complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp)) x ∂OrbitSurface.area Γ) :
    realSpectrum (ActualOperator.laplacian Γ hG) ⊆ Ici (1 / 4) := by
  let A := ActualOperator.laplacian Γ hG
  by_cases hSub : Subsingleton (ActualOperator.H Γ)
  · intro t ht
    exact (ht ⟨0, fun y => ⟨by simp, Subsingleton.elim _ _⟩,
      fun u => Subsingleton.elim _ _⟩).elim
  let : Nontrivial (ActualOperator.H Γ) := not_subsingleton_iff_nontrivial.mp hSub
  have hA := ActualOperator.laplacian_selfAdjoint Γ hG
  have hClosed := ActualOperator.actual_laplacian_closed Γ hG
  have hPos := ActualOperator.laplacian_nonnegative Γ hG
  have hForm (u : A.domain) :
      (1 / 4 : ℝ) * ‖(u : ActualOperator.H Γ)‖ ^ 2 ≤
      (inner ℂ (u : ActualOperator.H Γ) (A u)).re := by
    have hGraph : ((u : ActualOperator.H Γ), A u) ∈ ActualOperator.closedDifferentialGraph Γ := by
      rw [← ActualOperator.laplacian_graph Γ hG]
      exact A.mem_graph u
    have hPair := actual_closed_differentialGraph_form_quarter_of_compact Γ hCompact
      ((u : ActualOperator.H Γ), A u) hGraph
    change (1 / 4 : ℝ) * ‖(u : ActualOperator.H Γ)‖ ^ 2 ≤
      (inner ℂ (u : ActualOperator.H Γ) (A u)).re at hPair
    exact hPair
  obtain ⟨R,hRight,hLeft,hR,_⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hPos
  have hNorm : ‖R‖ ≤ (4 / 5 : ℝ) := by
    apply R.opNorm_le_bound (by norm_num)
    intro y
    obtain ⟨hy,hRy⟩ := hRight y
    by_cases h0 : R y = 0
    · rw [h0,norm_zero]
      positivity
    have hPositive : 0 < ‖R y‖ := norm_pos_iff.mpr h0
    have hPair : (5 / 4 : ℝ) * ‖R y‖ ^ 2 ≤ (inner ℂ (R y) y).re := by
      calc
        (5 / 4 : ℝ) * ‖R y‖ ^ 2 ≤ (inner ℂ (R y) (A ⟨R y,hy⟩ + R y)).re := by
          have hSquare : (inner ℂ (R y) (R y)).re = ‖R y‖ ^ 2 :=
            inner_self_eq_norm_sq (𝕜 := ℂ) (R y)
          rw [inner_add_right, Complex.add_re, hSquare]
          have h := hForm ⟨R y,hy⟩
          change (1 / 4 : ℝ) * ‖R y‖ ^ 2 ≤ (inner ℂ (R y) (A ⟨R y,hy⟩)).re at h
          linarith only [h]
        _ = _ := congrArg (fun z => (inner ℂ (R y) z).re) hRy
    have hCS := (Complex.re_le_norm (inner ℂ (R y) y)).trans (norm_inner_le_norm _ _)
    have hBound : ((5 / 4 : ℝ) * ‖R y‖) * ‖R y‖ ≤ ‖y‖ * ‖R y‖ := by
      simpa only [pow_two,mul_assoc,mul_comm ‖y‖] using hPair.trans hCS
    have hY := le_of_mul_le_mul_right hBound hPositive
    linarith only [hY]
  intro t ht
  have hNonneg := nonnegative_selfAdjoint_realSpectrum_subset A hA hClosed hPos ht
  have ht₁ : 0 < t + 1 := by
    change 0 ≤ t at hNonneg
    linarith only [hNonneg]
  have hRecip := (mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft t ht₁.ne').mp ht
  have hBound : (t + 1)⁻¹ ≤ (4 / 5 : ℝ) := by
    exact (le_abs_self _).trans ((spectrum.norm_le_norm_of_mem hRecip).trans hNorm)
  have hDiv : (1 : ℝ) / (t + 1) ≤ 4 / 5 := by simpa only [one_div] using hBound
  have h := (div_le_iff₀ ht₁).mp hDiv
  change (1 / 4 : ℝ) ≤ t
  linarith only [h]

end WP.V5.Spectral.Classical
