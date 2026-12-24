import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.AllocationScalars

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set Finset WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

lemma sqrt_sum_le_card_product {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ Real.sqrt (s.card : ℝ)*(∏ i ∈ s, Real.sqrt (f i)) := by
  classical
  have hsum : (∑ i ∈ s, f i) ≤ (s.card : ℝ)*(∏ i ∈ s, f i) := by
    calc
      _ ≤ ∑ _i ∈ s, ∏ j ∈ s, f j := sum_le_sum (fun i hi => by
        have hh := prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hi)
          (fun j hj => by have he : j=i := mem_singleton.mp hj;subst j;exact zero_le_one.trans (hf i hi))
          (fun j hj _ => hf j hj)
        simpa using hh)
      _ = _ := by simp
  calc
    _ ≤ Real.sqrt ((s.card : ℝ)*∏ i ∈ s, f i) := Real.sqrt_le_sqrt hsum
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_prod _ (fun i hi => zero_le_one.trans (hf i hi))]

/-- The full source square-root product bound. The displayed natural genus
condition is implied by the lemma's original g>=C(n+t²) domain. -/
theorem allocation_sqrt_product_bound (D : ComplementaryAllocation)
    (hlarge : D.carrierComplexity.toNat+2 ≤ D.g) :
    Real.sqrt (2*(D.g : ℝ)-1) /
      (∏ i ∈ D.stableVertices, Real.sqrt (complexity (D.genus i) (D.degree i) : ℝ)) ≤
      2*Real.sqrt (D.stableVertices.card : ℝ) := by
  obtain ⟨hm,hmEq,_hgs,hlo,_hhi,_hp1,_hpk,_hbk,hstable⟩ := allocation_scalar_budgets D
  have hlargeR : (D.carrierComplexity.toNat : ℝ)+2 ≤ D.g := by exact_mod_cast hlarge
  have hcusp : (0 : ℝ) ≤ D.carrierCusps := by positivity
  have hg0 : (0 : ℝ) ≤ D.g := by positivity
  have hH : (D.g : ℝ) ≤ ∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ) := by
    linarith
  have hone (i : Fin D.blocks) (hi : i ∈ D.stableVertices) :
      (1 : ℝ) ≤ complexity (D.genus i) (D.degree i) := by exact_mod_cast (hstable i hi).2
  have hprod : 0 < ∏ i ∈ D.stableVertices, Real.sqrt (complexity (D.genus i) (D.degree i) : ℝ) :=
    prod_pos (fun i hi => Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hone i hi)))
  have hfirst : Real.sqrt (2*(D.g : ℝ)-1) ≤
      2*Real.sqrt (∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ)) := by
    have hh := Real.sqrt_le_sqrt (show 2*(D.g : ℝ)-1 ≤
      4*(∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ)) by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
    norm_num at hh
    exact hh
  apply (div_le_iff₀ hprod).mpr
  calc
    _ ≤ 2*Real.sqrt (∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ)) := hfirst
    _ ≤ 2*(Real.sqrt (D.stableVertices.card : ℝ)*
        ∏ i ∈ D.stableVertices, Real.sqrt (complexity (D.genus i) (D.degree i) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sqrt_sum_le_card_product _ _ hone) (by norm_num)
    _ = _ := by ring

end WP.V5.Stage1.SublinearEnvelope
