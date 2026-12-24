import Papers.WP.Proof.HigherOrder.V5ExponentialSeparatingLabels
import Papers.WP.Proof.HigherOrder.ComplexSeparatingMajorant

/-! The complete original separatingSeries in the single-weight exponential norm. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

def exponentialSeparatingMajorant (N : ℕ) (B : ℝ) (e c g : WP.HigherOrder.Series) : WP.HigherOrder.Series :=
  ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
    if 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
      PowerSeries.C (B ^ (2 * u + s)) * (PowerSeries.X ^ (2 * u + s) *
        (geometricMajorant * (c ^ (2 * u + s) * g ^ u * e))) else 0

lemma exponentialSeparatingMajorant_coeff (N : ℕ) (B : ℝ) (e c g : WP.HigherOrder.Series) :
    PowerSeries.coeff N (exponentialSeparatingMajorant N B e c g) =
      ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
        if 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then B ^ (2 * u + s) *
          PowerSeries.coeff (N - (2 * u + s)) (geometricMajorant * (c ^ (2 * u + s) * g ^ u * e)) else 0 := by
  simp only [exponentialSeparatingMajorant, map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs with h
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos h.2]
  · simp

lemma actual_separatingSeries_exponential_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S T : ℝ) (N t : ℕ) (d : List ℕ),
      0 ≤ σ → σ ≤ σ₁ → ((d.length + 1 + N : ℕ) : ℝ) ≤ S → 1 ≤ T →
      ∀ (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series),
      (∀ i, 0 ≤ PowerSeries.coeff i e) → (∀ i, 0 ≤ PowerSeries.coeff i c) →
      (∀ i, 0 ≤ PowerSeries.coeff i g) →
      (∀ q, PowerSeries.constantCoeff (F.cusp q) = 1) →
      (∀ q, PowerSeries.constantCoeff (F.genus q) = 1) →
      (∀ loss q i : ℕ, 1 ≤ loss → loss ≤ N → 1 ≤ q → q ≤ d.length + 1 + loss → i + loss ≤ N →
        ‖PowerSeries.coeff i (F.cusp q)‖ ≤ S ^ i * PowerSeries.coeff i c) →
      (∀ loss q i : ℕ, 1 ≤ loss → loss ≤ N → 1 ≤ q → q ≤ d.length + 1 + loss → i + loss ≤ N →
        ‖PowerSeries.coeff i (F.genus q)‖ ≤ S ^ i * PowerSeries.coeff i g) →
      (∀ i : ℕ, i ≤ N - 1 → ∀ v : List ℕ, 1 ≤ v.length → v.length ≤ d.length + 1 →
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σ * v.sum)) →
      (∀ v : ℕ, ∀ b : List ℕ, Stable v b.length → ‖ComplexCanonical.smallW P R z v b‖ ≤
        Real.Gamma (complexity v b.length : ℝ) * T ^ complexity v b.length) →
      ‖PowerSeries.coeff N (ComplexCanonical.separatingSeries P R z F N t d)‖ ≤
        C₀ * S ^ N * PowerSeries.coeff N
          (exponentialSeparatingMajorant N (3 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) e c g) *
            Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hlayer⟩ := actual_separating_label_layer_majorant hρ hgap hK
  refine ⟨C₀, hC₀, ?_⟩
  intro P R z hw σ S T N t d hσ0 hσ hS hT F e c g he hc hg hc0 hg0 hcusp hgenus hprofile hsmall
  let B := 3 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS0 : 0 ≤ S := (Nat.cast_nonneg (d.length + 1 + N)).trans hS
  let Eσ := Real.exp (σ * (t :: d).sum)
  have hQ (u s : ℕ) : 0 ≤ PowerSeries.coeff (N - (2 * u + s))
      (geometricMajorant * (c ^ (2 * u + s) * g ^ u * e)) :=
    coeff_mul_nonneg geometricMajorant_coeff_nonneg
      (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg hc _) (coeff_pow_nonneg hg _)) he) _
  have hterm (u s : ℕ) :
      ‖PowerSeries.coeff N (if Stable u (s + 1) ∧ 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
        ∑ I ∈ Finset.powersetCard s (Finset.range d.length), ComplexCanonical.separatingConfiguration P R z F u t d I else 0)‖ ≤
      (C₀ * S ^ N * Eσ) * (if 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then B ^ (2 * u + s) *
        PowerSeries.coeff (N - (2 * u + s)) (geometricMajorant * (c ^ (2 * u + s) * g ^ u * e)) else 0) := by
    by_cases h : Stable u (s + 1) ∧ 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N
    · rw [if_pos h, if_pos h.2, map_sum]
      have hb := hlayer P R z hw σ S T N (N - (2 * u + s)) u s t d hσ0 hσ hS hT h.1 h.2.1
        (by omega) F e c g he hc hg hc0 hg0 hcusp hgenus hprofile hsmall
      dsimp only at hb
      rw [Nat.sub_add_cancel h.2.2] at hb
      exact ((norm_sum_le _ _).trans hb).trans_eq (by dsimp [B, Eσ]; ring)
    · rw [if_neg h, map_zero, norm_zero]
      have hpos : 0 ≤ (if 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then B ^ (2 * u + s) *
          PowerSeries.coeff (N - (2 * u + s)) (geometricMajorant * (c ^ (2 * u + s) * g ^ u * e)) else 0) := by
        split_ifs
        · exact mul_nonneg (pow_nonneg hB _) (hQ u s)
        · exact le_rfl
      exact mul_nonneg (by dsimp [Eσ]; positivity) hpos
  rw [ComplexCanonical.separatingSeries_sum_by_card]
  simp only [map_sum]
  calc
    _ ≤ ∑ u ∈ Finset.range (N + 1), ‖∑ s ∈ Finset.range (N + 1), PowerSeries.coeff N
        (if Stable u (s + 1) ∧ 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
          ∑ I ∈ Finset.powersetCard s (Finset.range d.length), ComplexCanonical.separatingConfiguration P R z F u t d I else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1), ‖PowerSeries.coeff N
        (if Stable u (s + 1) ∧ 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
          ∑ I ∈ Finset.powersetCard s (Finset.range d.length), ComplexCanonical.separatingConfiguration P R z F u t d I else 0)‖ :=
      Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1), (C₀ * S ^ N * Eσ) *
        (if 2 ≤ 2 * u + s ∧ 2 * u + s ≤ N then B ^ (2 * u + s) *
          PowerSeries.coeff (N - (2 * u + s)) (geometricMajorant * (c ^ (2 * u + s) * g ^ u * e)) else 0) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun s _ => hterm u s))
    _ = _ := by
      rw [exponentialSeparatingMajorant_coeff]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro s hs
      dsimp [B, Eσ]
      ring

#print axioms actual_separatingSeries_exponential_majorant

end WP.HigherOrder.V5
