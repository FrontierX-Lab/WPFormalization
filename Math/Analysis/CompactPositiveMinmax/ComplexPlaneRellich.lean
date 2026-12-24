import Math.Analysis.CompactPositiveMinmax.ComplexLocalRellich
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The complex local compactness criterion in the literal complex chart. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace WP.Analysis.CompactMinmax

set_option maxHeartbeats 1000000 in
-- Transport of the L² representatives uses the Euclidean isometry and derivative bound.
/-- Complex Euclidean Rellich on the complex plane, with its original
Lebesgue measure and real differential. -/
theorem totallyBounded_of_complex_plane_smooth_energy
    (S : Set (Lp ℂ 2 (volume : Measure ℂ))) {R M Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hMass : ∀ u ∈ S, ‖u‖ ≤ M)
    (hChart : ∀ u ∈ S, ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧
      tsupport f ⊆ closedBall 0 R ∧ f =ᵐ[volume] (u : ℂ → ℂ) ∧
      (∫ z, ‖fderiv ℝ f z‖ ^ 2) ≤ Λ ^ 2) : TotallyBounded S := by
  let E := EuclideanSpace ℝ (Fin 2)
  let J : E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let L := J.toContinuousLinearEquiv
  have hJ : MeasurePreserving (J : E → ℂ) := J.measurePreserving
  let P : Lp ℂ 2 (volume : Measure ℂ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    Lp.compMeasurePreservingₗᵢ ℂ (J : E → ℂ) hJ
  have hPart : TotallyBounded (P '' S) := by
    apply totallyBounded_of_complex_smooth_chart_energy _ (R := R) (M := M) (Λ := Λ) hΛ
    · rintro _ ⟨u, hu, rfl⟩
      rw [P.norm_map]
      exact hMass u hu
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨f, hf, hS, hAe, hD⟩ := hChart u hu
      let g := f ∘ L
      have hg : ContDiff ℝ 1 g := hf.comp L.contDiff
      have hfC : HasCompactSupport f :=
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hS
      have hgC : HasCompactSupport g := hfC.comp_homeomorph L.toHomeomorph
      have hgS : tsupport g ⊆ closedBall 0 R := by
        change tsupport (f ∘ L.toHomeomorph) ⊆ _
        rw [tsupport_comp_eq_preimage]
        intro w hw
        have hB := hS hw
        rw [mem_closedBall, dist_zero_right] at hB ⊢
        simpa only [L, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_toHomeomorph, J.norm_map] using hB
      have hgEq : g =ᵐ[volume] (P u : E → ℂ) := by
        have hEq := hJ.quasiMeasurePreserving.ae_eq_comp hAe
        exact hEq.trans (Lp.coeFn_compMeasurePreserving u hJ).symm
      refine ⟨g, hg, hgS, hgEq, ?_⟩
      have hGInt : Integrable (fun w : E ↦ ‖fderiv ℝ g w‖ ^ 2) :=
        integrable_sq_norm_fderiv hg hgC
      have hFInt : Integrable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) :=
        integrable_sq_norm_fderiv hf hfC
      have hComp : (∫ w : E, ‖fderiv ℝ f (J w)‖ ^ 2) = ∫ z : ℂ, ‖fderiv ℝ f z‖ ^ 2 :=
        hJ.integral_comp J.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2)
      have hIntComp := hJ.integrable_comp_of_integrable hFInt
      have hDiff : ∀ w : ℂ, DifferentiableAt ℝ f w := hf.differentiable (by simp)
      refine le_trans (integral_mono hGInt hIntComp (fun w ↦ ?_)) (hComp.trans_le hD)
      change ‖fderiv ℝ (f ∘ L) w‖ ^ 2 ≤ ‖fderiv ℝ f (J w)‖ ^ 2
      rw [fderiv_comp w (hDiff (L w)) L.differentiableAt, L.fderiv]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact ((fderiv ℝ f (J w)).opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) J.toLinearIsometry.norm_toContinuousLinearMap_le)
  have hPre : TotallyBounded (P ⁻¹' (P '' S)) :=
    totallyBounded_preimage P.isometry.isUniformInducing hPart
  refine hPre.subset (fun u hu ↦ ?_)
  change P u ∈ P '' S
  exact ⟨u, hu, rfl⟩

end WP.Analysis.CompactMinmax
