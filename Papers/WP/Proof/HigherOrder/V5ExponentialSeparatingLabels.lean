import Papers.WP.Proof.HigherOrder.V5ExponentialSeparatingConfiguration
import Papers.WP.Proof.HigherOrder.ComplexSeparatingLabelMajorant

/-! The actual separating labels and Gamma amplitude spend exactly r weights.
The displayed child data are finite order-induction data, not a completed bound. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_separating_label_layer_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S T : ℝ) (N n u s t : ℕ) (d : List ℕ),
      0 ≤ σ → σ ≤ σ₁ → ((d.length + 1 + N : ℕ) : ℝ) ≤ S → 1 ≤ T →
      Stable u (s + 1) → 2 ≤ 2 * u + s → n + (2 * u + s) ≤ N →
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
      let r := 2 * u + s
      (∑ I ∈ Finset.powersetCard s (Finset.range d.length),
        ‖PowerSeries.coeff (n + r) (ComplexCanonical.separatingConfiguration P R z F u t d I)‖) ≤
        C₀ * (3 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) ^ r * S ^ (n + r) *
          PowerSeries.coeff n (geometricMajorant * (c ^ r * g ^ u * e)) * Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hterm⟩ := actual_separating_configuration_majorant hρ hgap hK
  refine ⟨C₀, hC₀, ?_⟩
  intro P R z hw σ S T N n u s t d hσ0 hσ hS hT hst hr hn F e c g he hc hg hc0 hg0 hcusp hgenus hprofile hsmall
  let r := 2 * u + s
  let Bc := Real.Gamma ((r - 1 : ℕ) : ℝ) * T ^ (r - 1)
  let Q := PowerSeries.coeff n (geometricMajorant * (c ^ r * g ^ u * e))
  have hQ : 0 ≤ Q := coeff_mul_nonneg geometricMajorant_coeff_nonneg
    (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg hc r) (coeff_pow_nonneg hg u)) he) n
  have hrN : r ≤ N := by dsimp [r]; omega
  have hGamma : 0 < Real.Gamma ((r - 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos
    (by exact_mod_cast (show 0 < r - 1 by dsimp [r]; omega))
  have hBc : 0 ≤ Bc := by dsimp [Bc]; positivity
  have hNS : (N : ℝ) ≤ S :=
    (show (N : ℝ) ≤ ((d.length + 1 + N : ℕ) : ℝ) by
      exact_mod_cast (show N ≤ d.length + 1 + N by omega)).trans hS
  have hS0 : 0 ≤ S := (Nat.cast_nonneg N).trans hNS
  have hpoint (I : Finset ℕ) (hI : I ∈ Finset.powersetCard s (Finset.range d.length)) :
      ‖PowerSeries.coeff (n + r) (ComplexCanonical.separatingConfiguration P R z F u t d I)‖ ≤
        C₀ * (2 * (r : ℝ) + 1) * Bc * ‖ComplexCanonical.kernelA R z‖ ^ r * Real.exp r * S ^ n *
          Q * Real.exp (σ * (t :: d).sum) := by
    obtain ⟨hIs, hIc⟩ := Finset.mem_powersetCard.mp hI
    have hcard : I.card ≤ d.length := by simpa using Finset.card_le_card hIs
    have hb := hterm P R z hw σ S Bc N n u t d I hσ0 hσ hNS hBc hIs
      (by simpa only [hIc] using hr) (by simpa only [hIc] using hn) F e c g he hc hg hc0 hg0
      (by
        intro b hb i hi
        have hbr := Finset.mem_range.mp hb
        apply hcusp r (d.length + 1 - I.card + b) i (by dsimp [r]; omega) hrN (by omega)
          (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by
        intro b hb i hi
        have hbu := Finset.mem_range.mp hb
        apply hgenus r (d.length + 1 + 2 * b) i (by dsimp [r]; omega) hrN (by omega)
          (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by
        intro i hi v hv
        have hlen := selectedNat_length_le d ((Finset.range d.length) \ I)
        exact hprofile i (by omega) v (by omega) (by omega))
      (by
        intro v
        have hsmall' := ComplexCanonical.smallW_selected_gamma_bound P R z T hsmall u d I hIs
          (by simpa only [hIc] using hst) v
        simpa only [hIc] using hsmall')
    simpa only [ComplexCanonical.separatingConfiguration, r, Q, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, hIc] using hb
  have hcountS : ((d.length + 1 : ℕ) : ℝ) + r ≤ S := by
    have hrR : (r : ℝ) ≤ N := by exact_mod_cast hrN
    push_cast
    push_cast at hS
    linarith
  have hcount := separating_label_scale_budget (d.length + 1) r s (by dsimp [r]; omega)
    (by dsimp [r]; omega) T S hT hcountS
  simp only [Nat.add_sub_cancel] at hcount
  have heR : Real.exp (r : ℝ) = Real.exp 1 ^ r := by simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) r
  calc
    _ ≤ ∑ _I ∈ Finset.powersetCard s (Finset.range d.length),
        C₀ * (2 * (r : ℝ) + 1) * Bc * ‖ComplexCanonical.kernelA R z‖ ^ r * Real.exp r * S ^ n *
          Q * Real.exp (σ * (t :: d).sum) := Finset.sum_le_sum hpoint
    _ = (C₀ * ‖ComplexCanonical.kernelA R z‖ ^ r * Real.exp r * S ^ n * Q * Real.exp (σ * (t :: d).sum)) *
        ((d.length.choose s : ℝ) * (2 * (r : ℝ) + 1) * Real.Gamma ((r - 1 : ℕ) : ℝ) * T ^ (r - 1)) := by
      simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
      dsimp [Bc]
      ring
    _ ≤ (C₀ * ‖ComplexCanonical.kernelA R z‖ ^ r * Real.exp r * S ^ n * Q * Real.exp (σ * (t :: d).sum)) *
        (3 * T * S) ^ r := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by rw [heR, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_add]; ring

#print axioms actual_separating_label_layer_majorant

end WP.HigherOrder.V5
