import Papers.WP.Proof.Coefficients.V5CapProductTails.Decay
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CapProductTails
open Finset
open scoped BigOperators

lemma coefficient_mul_decay (β : ℝ) (hβ : β < -1)
    (A B : PowerSeries ℝ) (Ca Cb : ℝ) (hCa : 0 < Ca) (hCb : 0 < Cb)
    (hA : ∀ j, 0 ≤ PowerSeries.coeff j A ∧ PowerSeries.coeff j A ≤ Ca * powerTail β j)
    (hB : ∀ j, 0 ≤ PowerSeries.coeff j B ∧ PowerSeries.coeff j B ≤ Cb * powerTail β j)
    (j : ℕ) :
    0 ≤ PowerSeries.coeff j (A*B) ∧
      PowerSeries.coeff j (A*B) ≤
        (2 * (2 : ℝ)^(-β) * tailMass β * Ca * Cb) * powerTail β j := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact ⟨sum_nonneg (fun k _ => mul_nonneg (hA k).1 (hB (j-k)).1),
    convolution_decay β hβ (fun k => PowerSeries.coeff k A) (fun k => PowerSeries.coeff k B)
      Ca Cb hCa hCb hA hB j⟩

/-- Uniform finite-product closure. The parameter t is a common family
parameter, so the resulting constant remains uniform in that parameter. -/
theorem finite_product_decay {ι τ : Type*} (s : Finset ι) (β : ℝ) (hβ : β < -1)
    (F : τ → ι → PowerSeries ℝ)
    (hF : ∀ i ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ t j,
      0 ≤ PowerSeries.coeff j (F t i) ∧ PowerSeries.coeff j (F t i) ≤ C * powerTail β j) :
    ∃ C : ℝ, 0 < C ∧ ∀ t j,
      0 ≤ PowerSeries.coeff j (∏ i ∈ s, F t i) ∧
        PowerSeries.coeff j (∏ i ∈ s, F t i) ≤ C * powerTail β j := by
  classical
  revert hF
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1,by norm_num,?_⟩
    intro t j
    by_cases hj : j = 0
    · subst j
      norm_num [powerTail]
    · simpa only [prod_empty,PowerSeries.coeff_one,hj,ite_false,one_mul] using
        And.intro (le_refl (0 : ℝ)) (powerTail_pos β j).le
  | @insert i s hi ih =>
    intro hF
    obtain ⟨Ca,hCa,hA⟩ := hF i (mem_insert_self _ _)
    obtain ⟨Cb,hCb,hB⟩ := ih (fun k hk => hF k (mem_insert_of_mem hk))
    refine ⟨2 * (2 : ℝ)^(-β) * tailMass β * Ca * Cb,?_,?_⟩
    · exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) _)) (tailMass_pos β hβ)) hCa) hCb
    · intro t j
      rw [prod_insert hi]
      exact coefficient_mul_decay β hβ _ _ Ca Cb hCa hCb (hA t) (hB t) j

end WP.V5.Stage1.CapProductTails
