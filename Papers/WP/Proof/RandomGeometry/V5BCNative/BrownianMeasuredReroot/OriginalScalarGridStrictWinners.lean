import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarGridGlobalMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeRadialGridDensityComparison
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformOrderStatistics

/-! The actual original compact scalar bridge grid has strictly supported, distinct
gap minima almost surely, by its full native Lebesgue density. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private def strictOriginalScalarGridSupport (n : ℕ) : Set (OrdinaryBridgeClosedGrid n) :=
  originalScalarGridSupport n 0 0 ∩ {p | Function.Injective p.2}

private theorem measurableSet_strictOriginalScalarGridSupport (n : ℕ) :
    MeasurableSet (strictOriginalScalarGridSupport n) := by
  have h : {p : OrdinaryBridgeClosedGrid n | Function.Injective p.2} =
      ⋂ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i ≠ j), {p | p.2 i = p.2 j}ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun h i j hne he => hne (h he), fun h i j he => by
      by_contra hne
      exact h i j hne he⟩
  refine (measurableSet_originalScalarGridSupport n 0 0).inter ?_
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_snd)).compl

/-- For every fixed positive physical grid, the actual original scalar bridge grid is
strictly supported and its actual gap minima are pairwise different. -/
theorem ordinaryScalarBridgeGrid_ae_cyclic_support_and_distinct (n : ℕ)
    (Δ : Fin (n + 1) → ℝ≥0) (hΔ : ∀ i, 0 < Δ i) :
    ∀ᵐ p ∂ordinaryScalarBridgeMeasure (scalarGridDuration n Δ) 0 0,
      let q := discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p)
      q ∈ ordinaryBridgeCyclicSupport n ∧ Function.Injective q.2 := by
  let T := scalarGridDuration n Δ
  let ρ := ordinaryScalarBridgeMeasure T 0 0
  let q (p : C(Iic T, ℝ)) := discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p)
  let A := strictOriginalScalarGridSupport n
  let F : OrdinaryBridgeClosedGrid n → ℝ≥0∞ := Aᶜ.indicator fun _ => 1
  have hq : Measurable q :=
    (measurable_discardOrdinaryBridgeGridEndpoints n).comp (measurable_readScalarBridgeGrid n Δ)
  have hA : MeasurableSet A := measurableSet_strictOriginalScalarGridSupport n
  have hF : Measurable F := measurable_const.indicator hA.compl
  have hD : (∫⁻ p, ordinaryBridgeGridWeight n Δ 0 0 p * F p) = 0 := by
    have hDistinct : ∀ᵐ p ∂(volume : Measure (OrdinaryBridgeClosedGrid n)),
        Function.Injective p.2 := by
      have hp := ae_injective_finRealCoordinates (n + 1)
      exact Measure.quasiMeasurePreserving_snd.ae (by exact hp)
    calc
      _ = ∫⁻ _ : OrdinaryBridgeClosedGrid n, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [hDistinct] with p hp
        by_cases hs : p ∈ originalScalarGridSupport n 0 0
        · have hBad : p ∉ Aᶜ := fun h => h ⟨hs, hp⟩
          rw [show F p = 0 from Set.indicator_of_notMem hBad _, mul_zero]
        · rw [ordinaryBridgeGridWeight_eq_physicalGapProduct,
            Set.indicator_of_notMem hs, zero_mul]
      _ = _ := lintegral_zero
  have hEq := original_ordinaryScalarBridge_finiteGrid_joint_lintegral n Δ hΔ 0 0 F hF
  rw [hD] at hEq
  have hT : 0 < T := scalarGridDuration_pos n Δ hΔ
  have hPDF : gaussianPDF 0 T 0 ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos _ _ _ hT.ne')).ne'
  have hZero : (∫⁻ p, F (q p) ∂ρ) = 0 :=
    (mul_eq_zero.mp hEq).resolve_left hPDF
  rw [← lintegral_map hF hq] at hZero
  change (∫⁻ p, Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p ∂ρ.map q) = 0 at hZero
  rw [lintegral_indicator hA.compl, lintegral_const, one_mul, Measure.restrict_apply_univ] at hZero
  have hAE : ∀ᵐ p ∂ρ.map q, p ∈ A := by
    change {p : OrdinaryBridgeClosedGrid n | p ∈ A} ∈ ae (ρ.map q)
    rw [show {p : OrdinaryBridgeClosedGrid n | p ∈ A} = A from rfl]
    exact mem_ae_iff.mpr hZero
  have hBack := (ae_map_iff hq.aemeasurable hA).1 hAE
  filter_upwards [hBack] with p hp
  exact ⟨originalScalarGridSupport_zero_eq_cyclic n ▸ hp.1, hp.2⟩

end WP.V5.Brownian.MeasuredReroot
