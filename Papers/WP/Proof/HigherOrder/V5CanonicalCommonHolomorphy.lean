import Papers.WP.Proof.HigherOrder.CanonicalNormInduction
import Papers.WP.Proof.HigherOrder.ComplexHierarchyAnalyticStep

/-! Reuse the established polynomial estimates only to certify holomorphy of
same canonical coefficients. The new Gevrey-1 bounds are proved independently. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries Set

lemma canonical_holomorphy_from_actual_inputs (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (P : PsiTheory) (R : ℂ → ℂ) (ρ K A₀ T : ℝ) (hρ : 1 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hT : 1 ≤ T)
    (hwa : ∀ l, AnalyticOnNhd ℂ (WP.Analysis.complexWeightCoeff R l) Ω)
    (hba : ∀ l, AnalyticOnNhd ℂ (WP.Analysis.complexDilatonCoefficient R l) Ω)
    (hw : ∀ z ∈ Ω, ∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l)
    (hd : ∀ z ∈ Ω, ∀ l : ℕ, ‖WP.Analysis.complexDilatonCoefficient R l z‖ ≤ K / ρ ^ l)
    (hAa : AnalyticOnNhd ℂ (ComplexCanonical.kernelA R) Ω)
    (hA : ∀ z ∈ Ω, ComplexCanonical.kernelA R z ≠ 0 ∧ ‖ComplexCanonical.kernelA R z‖ ≤ A₀ ∧ ‖(ComplexCanonical.kernelA R z)⁻¹‖ ≤ A₀)
    (hsa : ∀ v d, AnalyticOnNhd ℂ (WP.Analysis.complexSmallW P R v d) Ω)
    (hsmall : ∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ∀ z ∈ Ω,
      ‖ComplexCanonical.smallW P R z v d‖ ≤ Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length) :
    ∀ j : ℕ,
      (∀ d, AnalyticOnNhd ℂ (fun z => ComplexCanonical.profileCoefficient P R z d j) Ω) ∧
      (∀ p, AnalyticOnNhd ℂ (fun z => ComplexCanonical.cuspCoefficient P R z p j) Ω) ∧
      (∀ p, AnalyticOnNhd ℂ (fun z => ComplexCanonical.genusCoefficient P R z p j) Ω) := by
  obtain ⟨B₀, M₀, hB₀, hM₀, hInv⟩ := ComplexCanonical.hierarchyJet_auxiliary_norm_invariant ρ K A₀ hρ hK hA₀
  let b : ℕ := ⌈B₀ + 2 * T * A₀⌉₊
  have hb : B₀ + 2 * T * A₀ ≤ (b : ℝ) := Nat.le_ceil _
  let M : ℝ := max M₀ 1
  have hM : 1 ≤ M := le_max_right _ _
  obtain ⟨U, h0, hfixed, hU, C₁, B₁, hC₁, hB₁, hgeometric⟩ := auxiliaryMajorantSolution_exists b
  let B : ℝ := max B₁ 1
  have hUnits (i : Fin 7) (j : ℕ) : PowerSeries.coeff j (auxiliarySolutionUnit U i) ≤ (C₁ + 1) * B ^ j := by
    rw [auxiliarySolutionUnit, map_add]
    have hOne : PowerSeries.coeff j (1 : WP.HigherOrder.Series) ≤ 1 := by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
    have hPow : B₁ ^ j ≤ B ^ j := pow_le_pow_left₀ hB₁.le (le_max_left _ _) j
    have hOnePow : 1 ≤ B ^ j := one_le_pow₀ (le_max_right _ _)
    calc
      _ ≤ 1 + C₁ * B ^ j := add_le_add hOne ((hgeometric i j).trans (mul_le_mul_of_nonneg_left hPow hC₁.le))
      _ ≤ _ := by nlinarith
  apply ComplexCanonical.canonical_holomorphy_of_exponential_profile_bound Ω hΩ P R ρ K hρ hK.le hwa
    (fun l z hz => hw z hz l) hba (fun l z hz => hd z hz l) hAa (fun z hz => (hA z hz).1) hsa T hT hsmall
    M hM (C₁ + 1) B (by positivity) (by dsimp [B]; positivity)
  intro j d hd' z hz
  have hh := (hInv P R z (hw z hz) (hd z hz) (hA z hz).2.1 (hA z hz).2.2 T hT
    (fun v d hs => hsmall v d hs z hz) b hb U h0 hfixed hU M (le_max_left _ _) j).1 j le_rfl d hd'
  change ‖ComplexCanonical.profileCoefficient P R z d j‖ ≤ _ at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hUnits 2 j) (by unfold profileOrderWeight; positivity)).trans_eq (by ring))

#print axioms canonical_holomorphy_from_actual_inputs
end WP.HigherOrder.V5
