import Papers.WP.Proof.HigherOrder.V5CanonicalHierarchyInduction
import Papers.WP.Proof.HigherOrder.ComplexCanonicalInputs
import Papers.WP.Proof.HigherOrder.V5CanonicalCommonHolomorphy

/-! Genuine single-factorial coefficient bounds on one common actual domain. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries Set

lemma canonical_coefficients_gevrey_one_on (Ω : Set ℂ) (P : PsiTheory) (R : ℂ → ℂ)
    (ρ K A₀ T σ : ℝ) (hρ : 1 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hT : 1 ≤ T)
    (hσ : 0 < σ) (hgap : σ < Real.log ρ)
    (hw : ∀ z ∈ Ω, ∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l)
    (hd : ∀ z ∈ Ω, ∀ l : ℕ, ‖WP.Analysis.complexDilatonCoefficient R l z‖ ≤ K / ρ ^ l)
    (hA : ∀ z ∈ Ω, ‖ComplexCanonical.kernelA R z‖ ≤ A₀ ∧ ‖(ComplexCanonical.kernelA R z)⁻¹‖ ≤ A₀)
    (hsmall : ∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ∀ z ∈ Ω,
      ‖ComplexCanonical.smallW P R z v d‖ ≤ Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length) :
    ∃ C B M : ℝ, 0 < C ∧ 0 < B ∧ 0 < M ∧
      (∀ j : ℕ, ∀ d : List ℕ, ∀ z ∈ Ω,
        ‖ComplexCanonical.profileCoefficient P R z d j‖ ≤ C * B ^ j * (d.length + M * j) ^ j * Real.exp (σ * d.sum)) ∧
      (∀ j p : ℕ, 1 ≤ p → ∀ z ∈ Ω,
        ‖ComplexCanonical.cuspCoefficient P R z p j‖ + ‖ComplexCanonical.genusCoefficient P R z p j‖ ≤
          C * B ^ j * (p + M * j) ^ j) := by
  have hgap' : Real.exp σ < ρ := (Real.lt_log_iff_exp_lt (by linarith : 0 < ρ)).mp hgap
  obtain ⟨B₀, hB₀, hInv⟩ := hierarchyJet_gevrey_invariant ρ (σ / 2) σ K (σ / 2) A₀ hρ hgap' hK
    (by positivity) (by positivity) (by linarith) hA₀
  let b : ℕ := ⌈B₀ + 6 * T * A₀ * Real.exp 1⌉₊
  have hb : B₀ + 6 * T * A₀ * Real.exp 1 ≤ (b : ℝ) := Nat.le_ceil _
  let M₀ : ℝ := max 2 σ
  have hM : 2 ≤ M₀ := le_max_left _ _
  have hMA : 2 * (σ / 2) ≤ M₀ := by linarith [le_max_right (2 : ℝ) σ]
  obtain ⟨U, h0, hfixed, hU, C₁, B₁, hC₁, hB₁, hgeometric⟩ := gevreyMajorantSolution_exists b
  let B : ℝ := max B₁ 1
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  have hUnits (i : Fin 7) (j : ℕ) : PowerSeries.coeff j (gevreySolutionUnit U i) ≤ (C₁ + 1) * B ^ j := by
    rw [gevreySolutionUnit, map_add]
    have hOne : PowerSeries.coeff j (1 : WP.HigherOrder.Series) ≤ 1 := by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
    have hPow : B₁ ^ j ≤ B ^ j := pow_le_pow_left₀ hB₁.le (le_max_left _ _) j
    have hOnePow : 1 ≤ B ^ j := one_le_pow₀ (le_max_right _ _)
    calc
      _ ≤ 1 + C₁ * B ^ j := add_le_add hOne ((hgeometric i j).trans (mul_le_mul_of_nonneg_left hPow hC₁.le))
      _ ≤ _ := by nlinarith
  have hTables (z : ℂ) (hz : z ∈ Ω) (N : ℕ) :
      GevreyJetInvariant M₀ (σ / 2) (σ / 2) N (ComplexCanonical.hierarchyJet P R z N) U :=
    hInv M₀ hM hMA P R z (hw z hz) (hd z hz) (hA z hz).1 (hA z hz).2 T hT
      (fun v d hs => hsmall v d hs z hz) b hb U h0 hfixed hU N
  have hs (p j : ℕ) : exponentialOrderScale M₀ (σ / 2) p j = (p : ℝ) + (M₀ / (σ / 2)) * j := by
    unfold exponentialOrderScale
    ring
  have hpr (j : ℕ) (d : List ℕ) (z : ℂ) (hz : z ∈ Ω) :
      ‖ComplexCanonical.profileCoefficient P R z d j‖ ≤
        (C₁ + 1) * B ^ j * (d.length + (M₀ / (σ / 2)) * j) ^ j * Real.exp (σ * d.sum) := by
    have hh := (hTables z hz j (σ / 2) (by positivity) le_rfl).1 j le_rfl d
    change ‖ComplexCanonical.profileCoefficient P R z d j‖ ≤ _ at hh
    rw [hs] at hh
    have he : σ / 2 + σ / 2 = σ := by ring
    rw [he] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hUnits 2 j) (by positivity)) (Real.exp_pos _).le).trans_eq (by ring))
  have hcu (j p : ℕ) (hp : 1 ≤ p) (z : ℂ) (hz : z ∈ Ω) :
      ‖ComplexCanonical.cuspCoefficient P R z p j‖ ≤ (C₁ + 1) * B ^ j * (p + (M₀ / (σ / 2)) * j) ^ j := by
    have hh := (hTables z hz j (σ / 2) (by positivity) le_rfl).2.1 j le_rfl p hp
    change ‖ComplexCanonical.cuspCoefficient P R z p j‖ ≤ _ at hh
    rw [hs] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hUnits 3 j) (by positivity)).trans_eq (by ring))
  have hge (j p : ℕ) (hp : 1 ≤ p) (z : ℂ) (hz : z ∈ Ω) :
      ‖ComplexCanonical.genusCoefficient P R z p j‖ ≤ (C₁ + 1) * B ^ j * (p + (M₀ / (σ / 2)) * j) ^ j := by
    by_cases hp1 : p = 1
    · subst p
      have hh := (hTables z hz j (σ / 2) (by positivity) le_rfl).2.2.2 j le_rfl
      change ‖ComplexCanonical.genusCoefficient P R z 1 j‖ ≤ _ at hh
      rw [hs] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hUnits 6 j) (by positivity)).trans_eq (by ring))
    · have hh := (hTables z hz j (σ / 2) (by positivity) le_rfl).2.2.1 j le_rfl p (by omega)
      change ‖ComplexCanonical.genusCoefficient P R z p j‖ ≤ _ at hh
      rw [hs] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hUnits 4 j) (by positivity)).trans_eq (by ring))
  refine ⟨2 * (C₁ + 1), B, M₀ / (σ / 2), by positivity, hB, by dsimp [M₀]; positivity, ?_, ?_⟩
  · intro j d z hz
    exact (hpr j d z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : C₁ + 1 ≤ 2 * (C₁ + 1)) (by positivity))
        (by positivity)) (Real.exp_pos _).le)
  · intro j p hp z hz
    exact (add_le_add (hcu j p hp z hz) (hge j p hp z hz)).trans_eq (by ring)

lemma common_complex_gevrey_one_coefficients (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (R : ℂ → ℂ) (ρ : ℝ), IsOpen Ω ∧ Convex ℝ Ω ∧
      (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧ 1 < ρ ∧ AnalyticOnNhd ℂ R Ω ∧
      (∀ (Y : ℝ), Y ∈ Icc (0 : ℝ) y₀ → ∀ j : ℕ,
        (∀ d, ComplexCanonical.profileCoefficient P R (Y : ℂ) d j = (WP.HigherOrder.profileCoefficient P Y d j : ℂ)) ∧
        (∀ p, ComplexCanonical.cuspCoefficient P R (Y : ℂ) p j = (WP.HigherOrder.cuspCoefficient P Y p j : ℂ)) ∧
        (∀ p, ComplexCanonical.genusCoefficient P R (Y : ℂ) p j = (WP.HigherOrder.genusCoefficient P Y p j : ℂ))) ∧
      (∀ j : ℕ,
        (∀ d, AnalyticOnNhd ℂ (fun z => ComplexCanonical.profileCoefficient P R z d j) Ω) ∧
        (∀ p, AnalyticOnNhd ℂ (fun z => ComplexCanonical.cuspCoefficient P R z p j) Ω) ∧
        (∀ p, AnalyticOnNhd ℂ (fun z => ComplexCanonical.genusCoefficient P R z p j) Ω)) ∧
      (∀ σ : ℝ, 0 < σ → σ < Real.log ρ → ∃ C B M : ℝ, 0 < C ∧ 0 < B ∧ 0 < M ∧
        (∀ j : ℕ, ∀ d : List ℕ, ∀ z ∈ Ω,
          ‖ComplexCanonical.profileCoefficient P R z d j‖ ≤ C * B ^ j * (d.length + M * j) ^ j * Real.exp (σ * d.sum)) ∧
        (∀ j p : ℕ, 1 ≤ p → ∀ z ∈ Ω,
          ‖ComplexCanonical.cuspCoefficient P R z p j‖ + ‖ComplexCanonical.genusCoefficient P R z p j‖ ≤ C * B ^ j * (p + M * j) ^ j)) := by
  obtain ⟨Ω, R, ρ, K, A₀, hΩ, hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw, hR0, hR', hA, hAb, hcoef, hbound,
    hcrit, hmom, hsmallA, hsmallB, hphysical⟩ := ComplexCanonical.common_complex_canonical_inputs
  obtain ⟨T, hT, hsmall⟩ := hsmallB P
  have hhol := canonical_holomorphy_from_actual_inputs Ω hΩ P R ρ K A₀ T hρ hK hA₀ hT
    (fun l => (hcoef l).2.1) (fun l => (hcoef l).2.2.1)
    (fun z hz l => (hbound z hz l).2.1) (fun z hz l => (hbound z hz l).2.2)
    hA hAb (fun v d => (hsmallA P v d).1) hsmall
  refine ⟨Ω, R, ρ, hΩ, hΩv, hcover, hρ, hR, hphysical P, hhol, ?_⟩
  intro σ hσ hgap
  exact canonical_coefficients_gevrey_one_on Ω P R ρ K A₀ T σ hρ hK hA₀ hT hσ hgap
    (fun z hz l => (hbound z hz l).2.1) (fun z hz l => (hbound z hz l).2.2)
    (fun z hz => (hAb z hz).2) hsmall

#print axioms canonical_coefficients_gevrey_one_on
#print axioms common_complex_gevrey_one_coefficients
end WP.HigherOrder.V5
