import Papers.WP.Proof.HigherOrder.V5ExponentialSeparatingKernel
import Papers.WP.Proof.HigherOrder.V5CoefficientSumAlgebra

/-! The same original ratioSeries outside the actual kernel sum is identified
with the jointly estimated kernel; the unit and summability are proved. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_separating_configuration_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S B : ℝ) (N n u t : ℕ) (d : List ℕ) (I : Finset ℕ),
      0 ≤ σ → σ ≤ σ₁ → (N : ℝ) ≤ S → 0 ≤ B → I ⊆ Finset.range d.length →
      2 ≤ 2 * u + I.card → n + (2 * u + I.card) ≤ N →
      ∀ (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series),
      (∀ i, 0 ≤ PowerSeries.coeff i e) → (∀ i, 0 ≤ PowerSeries.coeff i c) →
      (∀ i, 0 ≤ PowerSeries.coeff i g) →
      (∀ q, PowerSeries.constantCoeff (F.cusp q) = 1) →
      (∀ q, PowerSeries.constantCoeff (F.genus q) = 1) →
      (∀ b ∈ Finset.range (2 * u + I.card), ∀ i : ℕ, i ≤ n →
        ‖PowerSeries.coeff i (F.cusp (d.length + 1 - I.card + b))‖ ≤ S ^ i * PowerSeries.coeff i c) →
      (∀ b ∈ Finset.range u, ∀ i : ℕ, i ≤ n →
        ‖PowerSeries.coeff i (F.genus (d.length + 1 + 2 * b))‖ ≤ S ^ i * PowerSeries.coeff i g) →
      (∀ i : ℕ, i ≤ n → ∀ v : List ℕ,
        v.length = (selectedNat d ((Finset.range d.length) \ I)).length + 1 →
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σ * v.sum)) →
      (∀ v : ℕ, ‖ComplexCanonical.smallW P R z u (v :: selectedNat d I)‖ ≤ B) →
      let r := 2 * u + I.card
      ‖PowerSeries.coeff (n + r) (ComplexCanonical.ratioSeries R z F (d.length + 1) u I.card *
        ComplexCanonical.coefficientSum (fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) *
          ∑ v ∈ Finset.range (t + l - 1), PowerSeries.C (ComplexCanonical.smallW P R z u (v :: selectedNat d I)) *
            ComplexCanonical.complexityShift (r : ℂ)
              (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I)))))‖ ≤
        C₀ * (2 * (r : ℝ) + 1) * B * ‖ComplexCanonical.kernelA R z‖ ^ r * Real.exp r * S ^ n *
          PowerSeries.coeff n (geometricMajorant * (c ^ r * g ^ u * e)) * Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := actual_separating_joint_kernel_majorant hρ hgap hK
  refine ⟨C₀, hC₀, ?_⟩
  intro P R z hw σ S B N n u t d I hσ0 hσ hS hB hI hr hn F e c g he hc hg hc0 hg0 hcusp hgenus hprofile hsmall
  let r := 2 * u + I.card
  let a := ComplexCanonical.ratioCoreSeries F (d.length + 1) u I.card
  let G : ℕ → PowerSeries ℂ := fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) *
    ∑ v ∈ Finset.range (t + l - 1), PowerSeries.C (ComplexCanonical.smallW P R z u (v :: selectedNat d I)) *
      ComplexCanonical.complexityShift (r : ℂ)
        (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I)))
  let L : ℕ → PowerSeries ℂ := fun l => ∑ v ∈ Finset.range (t + l - 1),
    PowerSeries.C (ComplexCanonical.smallW P R z u (v :: selectedNat d I)) *
      (a * ComplexCanonical.complexityShift (r : ℂ)
        (F.profile ((t + l - 2 - v) :: selectedNat d ((Finset.range d.length) \ I))))
  have halg (l : ℕ) : a * G l = PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) * L l := by
    dsimp only [G, L]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  have hsum (k : ℕ) (hk : k ≤ n) : Summable (fun l : ℕ => PowerSeries.coeff k (a * G l)) := by
    have hs := (hkernel P R z hw σ S B N k u t d I hσ0 hσ hS hB hI hr (by omega)
      F e c g he hc hg
      (fun b hb i hi => hcusp b hb i (hi.trans hk))
      (fun b hb i hi => hgenus b hb i (hi.trans hk))
      (fun i hi v hv => hprofile i (hi.trans hk) v hv) hsmall).1
    simpa only [halg, PowerSeries.coeff_C_mul] using hs
  have ha0 : PowerSeries.constantCoeff a ≠ 0 := by
    dsimp only [a]
    rw [actual_ratioCore_constant_one F _ _ _ hc0 hg0]
    norm_num
  have htransport : PowerSeries.coeff n (a * ComplexCanonical.coefficientSum G) =
      PowerSeries.coeff n (ComplexCanonical.coefficientSum (fun l =>
        PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) * L l)) := by
    rw [coefficientSum_mul_left_of_unit_joint a ha0 G n hsum]
    exact congrArg (fun H : ℕ → PowerSeries ℂ => PowerSeries.coeff n (ComplexCanonical.coefficientSum H))
      (funext halg)
  have hb := (hkernel P R z hw σ S B N n u t d I hσ0 hσ hS hB hI hr hn
    F e c g he hc hg hcusp hgenus hprofile hsmall).2
  have hser : ComplexCanonical.ratioSeries R z F (d.length + 1) u I.card *
      ComplexCanonical.coefficientSum G = PowerSeries.C (ComplexCanonical.kernelA R z ^ r) *
        (PowerSeries.X ^ r * (a * ComplexCanonical.coefficientSum G)) := by
    dsimp [ComplexCanonical.ratioSeries, a, ComplexCanonical.ratioCoreSeries, r]
    rw [mul_pow, ← map_pow]
    ring
  change ‖PowerSeries.coeff (n + r) (ComplexCanonical.ratioSeries R z F (d.length + 1) u I.card *
    ComplexCanonical.coefficientSum G)‖ ≤ _
  rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul, norm_pow, htransport]
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)

#print axioms actual_separating_configuration_majorant

end WP.HigherOrder.V5
