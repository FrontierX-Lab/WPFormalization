import Papers.WP.Proof.HigherOrder.V5ExponentialRatioCore
import Papers.WP.Proof.HigherOrder.V5GevreySeparatingCount
import Papers.WP.Proof.HigherOrder.ComplexSeparatingKernelMajorant

/-! The bounded-component node support removes the path count from the true
separating kernel, while keeping the complete ratio core and its joint shift. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_separating_joint_kernel_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S B : ℝ) (N n u t : ℕ) (d : List ℕ) (I : Finset ℕ),
      0 ≤ σ → σ ≤ σ₁ → (N : ℝ) ≤ S → 0 ≤ B → I ⊆ Finset.range d.length →
      2 ≤ 2 * u + I.card → n + (2 * u + I.card) ≤ N →
      ∀ (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series),
      (∀ i, 0 ≤ PowerSeries.coeff i e) → (∀ i, 0 ≤ PowerSeries.coeff i c) →
      (∀ i, 0 ≤ PowerSeries.coeff i g) →
      (∀ b ∈ Finset.range (2 * u + I.card), ∀ i : ℕ, i ≤ n →
        ‖PowerSeries.coeff i (F.cusp (d.length + 1 - I.card + b))‖ ≤ S ^ i * PowerSeries.coeff i c) →
      (∀ b ∈ Finset.range u, ∀ i : ℕ, i ≤ n →
        ‖PowerSeries.coeff i (F.genus (d.length + 1 + 2 * b))‖ ≤ S ^ i * PowerSeries.coeff i g) →
      (∀ i : ℕ, i ≤ n → ∀ v : List ℕ,
        v.length = (selectedNat d ((Finset.range d.length) \ I)).length + 1 →
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σ * v.sum)) →
      (∀ v : ℕ, ‖ComplexCanonical.smallW P R z u (v :: selectedNat d I)‖ ≤ B) →
      let r := 2 * u + I.card
      let L := fun l => ∑ v ∈ Finset.range (t + l - 1),
        PowerSeries.C (ComplexCanonical.smallW P R z u (v :: selectedNat d I)) *
          (ComplexCanonical.ratioCoreSeries F (d.length + 1) u I.card *
            ComplexCanonical.complexityShift (r : ℂ)
              (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I))))
      Summable (fun l : ℕ => WP.Analysis.complexWeightCoeff R l z * PowerSeries.coeff n (L l)) ∧
      ‖PowerSeries.coeff n (ComplexCanonical.coefficientSum (fun l =>
        PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) * L l))‖ ≤
        C₀ * (2 * (r : ℝ) + 1) * B * Real.exp r * S ^ n *
          PowerSeries.coeff n (geometricMajorant * (c ^ r * g ^ u * e)) * Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hop⟩ := exponential_coefficient_sum_bound hρ hgap hK 0
  refine ⟨C₀, hC₀, ?_⟩
  intro P R z hw σ S B N n u t d I hσ0 hσ hS hB hI hr hn F e c g he hc hg hcusp hgenus hprofile hsmall
  let r := 2 * u + I.card
  let Q := geometricMajorant * (c ^ r * g ^ u * e)
  have hQ : 0 ≤ PowerSeries.coeff n Q := coeff_mul_nonneg geometricMajorant_coeff_nonneg
    (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg hc r) (coeff_pow_nonneg hg u)) he) n
  have hS0 : 0 ≤ S := (Nat.cast_nonneg N).trans hS
  let E := Real.exp (r : ℝ) * S ^ n * PowerSeries.coeff n Q
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hS0 _)) hQ
  let L : ℕ → PowerSeries ℂ := fun l => ∑ v ∈ Finset.range (t + l - 1),
    PowerSeries.C (ComplexCanonical.smallW P R z u (v :: selectedNat d I)) *
      (ComplexCanonical.ratioCoreSeries F (d.length + 1) u I.card *
        ComplexCanonical.complexityShift (r : ℂ)
          (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I))))
  have hL (l : ℕ) : ‖PowerSeries.coeff n (L l)‖ ≤
      ((2 * (r : ℝ) + 1) * B * E) * ((l : ℝ) + 1) ^ 0 * Real.exp (σ * ((t :: d).sum + l)) := by
    let El := Real.exp (σ * ((t :: d).sum + l))
    let el : WP.HigherOrder.Series := PowerSeries.C El * e
    have hel (i : ℕ) : 0 ≤ PowerSeries.coeff i el := by
      simp only [el, PowerSeries.coeff_C_mul]
      exact mul_nonneg (Real.exp_pos _).le (he i)
    have hpoint (v : ℕ) (_hv : v ≤ 2 * r) :
        ‖ComplexCanonical.smallW P R z u (v :: selectedNat d I) *
          PowerSeries.coeff n (ComplexCanonical.ratioCoreSeries F (d.length + 1) u I.card *
            ComplexCanonical.complexityShift (r : ℂ)
              (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I))))‖ ≤ B * E * El := by
      have hsum : ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I)).sum ≤ (t :: d).sum + l := by
        have hs := selectedNat_sum_le d ((Finset.range d.length) \ I)
        simp only [List.sum_cons]
        omega
      have hf (i : ℕ) (hi : i ≤ n) :
          ‖PowerSeries.coeff i (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I)))‖ ≤
            S ^ i * PowerSeries.coeff i el := by
        have hp := hprofile i hi ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I)) (by simp)
        dsimp only [el]
        rw [PowerSeries.coeff_C_mul]
        have hExp : Real.exp (σ * (((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I)).sum : ℝ)) ≤ El :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hσ0)
        exact hp.trans ((mul_le_mul_of_nonneg_left hExp (mul_nonneg (pow_nonneg hS0 _) (he i))).trans_eq (by ring))
      have hb := actual_ratioCore_child_single_weight F (d.length + 1) u I.card n N S (by omega) hn hS
        c g el _ hc hg hel hcusp hgenus hf
      have hmaj : geometricMajorant * (c ^ r * g ^ u * el) = PowerSeries.C El * Q := by dsimp [el, Q]; ring
      conv at hb => rhs; rw [hmaj, PowerSeries.coeff_C_mul]
      rw [norm_mul]
      exact (mul_le_mul (hsmall v) hb (norm_nonneg _) hB).trans_eq (by dsimp [E]; ring)
    have hlen : (selectedNat d I).length = I.card := ComplexCanonical.selectedNat_length_eq_card d I hI
    have hb := bounded_component_node_norm_sum P R z u I.card r (t + l - 1) (selectedNat d I) rfl hlen
      (fun v => PowerSeries.coeff n (ComplexCanonical.ratioCoreSeries F (d.length + 1) u I.card *
        ComplexCanonical.complexityShift (r : ℂ)
          (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I)))))
      (mul_nonneg (mul_nonneg hB hE) (Real.exp_pos _).le) hpoint
    simp only [L, map_sum, PowerSeries.coeff_C_mul]
    exact hb.trans_eq (by simp only [pow_zero, mul_one]; dsimp [El]; ring)
  have hb := hop (fun l => WP.Analysis.complexWeightCoeff R l z) hw σ hσ (t :: d).sum n
    ((2 * (r : ℝ) + 1) * B * E) (by positivity) L hL
  refine ⟨hb.1, ?_⟩
  exact hb.2.trans_eq (by dsimp [E, Q]; ring)

#print axioms actual_separating_joint_kernel_majorant

end WP.HigherOrder.V5
