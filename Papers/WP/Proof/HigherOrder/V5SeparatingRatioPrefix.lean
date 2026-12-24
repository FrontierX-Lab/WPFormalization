import Papers.WP.Proof.HigherOrder.V5SeparatingJointPrefix
import Papers.WP.Proof.HigherOrder.RatioFactorEncoding

/-! The literal finite ratio-factor prefix receives one joint exponential
loss cost, independent of the number of cusp/genus factors. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma range_cusp_denominator_sum_le (r a : ℕ) :
    (∑ k ∈ Finset.range a, if k < r then (1 : ℕ) else 0) ≤ r := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    by_cases ha : a < r
    · have hpre : (∑ k ∈ Finset.range a, if k < r then (1 : ℕ) else 0) ≤ a := by
        calc
          _ ≤ ∑ _k ∈ Finset.range a, (1 : ℕ) := Finset.sum_le_sum (fun k hk => by split_ifs <;> omega)
          _ = _ := by simp
      rw [ite_eq_left ha]
      omega
    · simpa only [ite_eq_right ha, add_zero] using ih

lemma formal_large_ratio_prefix_geometric (F : HierarchyJet) (p j s a n L : ℕ) (C B S : ℝ)
    (hr : 1 ≤ 2 * j + s) (ha : a ≤ (2 * j + s) + j) (hn : n + (2 * j + s) ≤ L)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hS : (L : ℝ) ≤ S)
    (hcusp : ∀ b : ℕ, b < 2 * j + s → ∀ i : ℕ, i ≤ n →
      |PowerSeries.coeff i (F.cusp (p - s + b))| ≤ C * B ^ i * S ^ i)
    (hgenus : ∀ b : ℕ, b < j → ∀ i : ℕ, i ≤ n →
      |PowerSeries.coeff i (F.genus (p + 2 * b))| ≤ C * B ^ i * S ^ i) :
    |PowerSeries.coeff n (∏ k ∈ Finset.range a, formalLargeRatioFactor F p j s k)| ≤
      (Real.exp 1 * (2 * C) ^ 3) ^ (2 * j + s) * (2 * B) ^ n * S ^ n := by
  let r := 2 * j + s
  let fs : ℕ → Series := fun k => if k < r then F.cusp (p - s + k) else F.genus (p + 2 * (k - r))
  let cs : ℕ → ℝ := fun k => if k < r then ((r - k : ℕ) : ℝ) else 0
  let ds : ℕ → ℕ := fun k => if k < r then 1 else 0
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hD : 1 ≤ Real.exp 1 * (2 * C) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ (by linarith : 1 ≤ 2 * C))
  by_cases ha0 : a = 0
  · subst a
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with hn0
    · subst n
      simpa only [abs_one, pow_zero, mul_one] using one_le_pow₀ hD (n := 2 * j + s)
    · simp only [abs_zero]
      positivity
  have hden1 : 1 ≤ ∑ k ∈ Finset.range a, ds k := by
    have hmem : 0 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
    have ht := Finset.single_le_sum (fun k (_hk : k ∈ Finset.range a) => Nat.zero_le (ds k)) hmem
    simpa only [ds, ite_eq_left (show 0 < r by dsimp [r]; omega)] using ht
  have hdenr : (∑ k ∈ Finset.range a, ds k) ≤ r := range_cusp_denominator_sum_le r a
  have hprod : (∏ k ∈ Finset.range a, formalLargeRatioFactor F p j s k) =
      ∏ k ∈ Finset.range a, complexityShift (cs k) (fs k) *
        ((1 - PowerSeries.C (cs k) * PowerSeries.X : Series)⁻¹) ^ ds k := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hkr : k < r
    · have hkrRaw : k < 2 * j + s := hkr
      have hcast : ((2 * j + s : ℕ) : ℝ) - k = ((r - k : ℕ) : ℝ) := by
        dsimp [r]
        rw [Nat.cast_sub (by omega)]
      simp only [formalLargeRatioFactor, ite_eq_left hkrRaw, cs, fs, ds, ite_eq_left hkr, pow_one]
      rw [hcast]
    · have hkrRaw : ¬ k < 2 * j + s := hkr
      simp only [formalLargeRatioFactor, ite_eq_right hkrRaw, cs, fs, ds, ite_eq_right hkr, complexityShift_zero, pow_zero, mul_one]
      rfl
  rw [hprod]
  exact real_shifted_product_geometric_prefix_bound (Finset.range a) fs cs ds r n L C B S hr hC hB hS hden1 hdenr
    (by dsimp [r] at *; omega) (by simp only [Finset.card_range]; dsimp [r] at *; omega)
    (by
      intro k hk
      dsimp only [cs]
      split_ifs
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.sub_le r k
      · simp only [abs_zero]
        exact Nat.cast_nonneg r)
    (by
      intro k hk i hi
      have hka : k < a := Finset.mem_range.mp hk
      dsimp only [fs]
      split_ifs with hkr
      · exact hcusp k hkr i hi
      · exact hgenus (k - r) (by dsimp [r] at *; omega) i hi)

#print axioms range_cusp_denominator_sum_le
#print axioms formal_large_ratio_prefix_geometric
end WP.HigherOrder.V5
