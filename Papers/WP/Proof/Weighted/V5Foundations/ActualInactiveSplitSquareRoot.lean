import Papers.WP.Proof.Weighted.PartitionProfile
/-! The exact source H33 square-root profile bound, retaining the original
clipped weights and full source statement. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInactiveSplitProof
open Set
theorem inactive_split_weight_sqrt_proved (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ g pivot : ℕ, ∀ d : List ℕ, 2 ≤ g →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      ∀ g₁ : ℕ, g₁ ≤ g → ∀ I ⊆ Finset.range d.length,
      let e₁ := selectedNat d I
      let e₂ := selectedNat d ((Finset.range d.length) \ I)
      ∀ u v : ℕ, Stable g₁ (e₁.length+1) → Stable (g-g₁) (e₂.length+1) →
        (u::e₁).sum ≤ dimension g₁ (e₁.length+1) →
        (v::e₂).sum ≤ dimension (g-g₁) (e₂.length+1) →
        clippedWeight c (u::e₁)*clippedWeight c (v::e₂)/clippedWeight c (pivot::d) ≤
          C*Real.sqrt (((I.card:ℝ)+2)*complexity g (d.length+1)) /
            Real.sqrt ((inactive d).choose (inactive e₁)) := by
  obtain ⟨C,hC,hbound⟩ := clippedWeight_partition_binomial c hc
  refine ⟨C,hC,?_⟩
  intro g pivot d hg _ g1 _ I hI
  dsimp only
  intro u v _ _ _ _
  let e1 := selectedNat d I
  let e2 := selectedNat d ((Finset.range d.length)\I)
  let h := complexity g (d.length+1)
  have hp : (e1++e2).Perm d := selectedNat_partition_perm d I
  have he1 : e1.length=I.card := selectedNat_length d I hI
  have helen : e1.length+e2.length=d.length := by simpa only [List.length_append] using hp.length_eq
  have hi1 : (inactive e1:ℝ)+1≤(I.card:ℝ)+1 := by
    exact_mod_cast (show inactive e1+1≤I.card+1 by have he:=inactive_le_length e1;omega)
  have hi2 : (inactive e2:ℝ)+1≤(h:ℝ) := by
    have hn : d.length+1≤h := by dsimp [h];unfold complexity;omega
    exact_mod_cast (show inactive e2+1≤h by have he:=inactive_le_length e2;omega)
  have hraw : ((inactive e1:ℝ)+1)*((inactive e2:ℝ)+1)≤((I.card:ℝ)+2)*(h:ℝ) := by
    have he := mul_le_mul hi1 hi2 (by positivity : 0≤(inactive e2:ℝ)+1) (by positivity : 0≤(I.card:ℝ)+1)
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg h))
  have hroot := Real.sqrt_le_sqrt hraw
  have hw := hbound pivot d e1 e2 u v hp
  norm_num only [Nat.cast_add,Nat.cast_one] at hw
  apply hw.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hC.le)
    (Real.sqrt_nonneg ((inactive d).choose (inactive e1)))

end WP.V5.FoundationsInactiveSplitProof
