import Mathlib

/-! Elementary real weighted geometric tails. The coefficients are numerical
weights, never an assumed probability law or desired remainder. -/

noncomputable section
namespace WP.V5.Stage1.CuspAllocation
open Set Filter Asymptotics
open scoped Topology

lemma weighted_power_summable (a : ℕ → ℝ) (ha : ∀ q, 0 ≤ a q ∧ a q ≤ 1)
    (p : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun q : ℕ => a q*z^(q+p)) := by
  have hs := (summable_geometric_of_lt_one hz0 hz1).mul_left (z^p)
  apply hs.of_nonneg_of_le (fun q => mul_nonneg (ha q).1 (pow_nonneg hz0 _))
  intro q
  calc
    a q*z^(q+p) ≤ 1*z^(q+p) := mul_le_mul_of_nonneg_right (ha q).2 (pow_nonneg hz0 _)
    _ = z^p*z^q := by rw [pow_add]; ring

lemma weighted_power_remainder_bound (a : ℕ → ℝ) (ha : ∀ q, 0 ≤ a q ∧ a q ≤ 1)
    (p : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hzhalf : z ≤ 1/2) :
    |(∑' q : ℕ, a q*z^(q+p))-a 0*z^p| ≤ 2*z^(p+1) := by
  have hz1 : z < 1 := by linarith
  have hs := weighted_power_summable a ha p z hz0 hz1
  have ht := weighted_power_summable (fun q => a (q+1)) (fun q => ha (q+1)) (p+1) z hz0 hz1
  have he := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add] at he
  have hshift : (fun q : ℕ => a (q+1)*z^(q+1+p)) =
      (fun q : ℕ => a (q+1)*z^(q+(p+1))) := by
    funext q
    simp only [Nat.add_assoc, Nat.add_comm 1 p]
  rw [hshift] at he
  have hrem : (∑' q : ℕ, a q*z^(q+p))-a 0*z^p =
      ∑' q : ℕ, a (q+1)*z^(q+(p+1)) := by linarith only [he]
  have hgeo := (hasSum_geometric_of_lt_one hz0 hz1).mul_left (z^(p+1))
  have hbound : (∑' q : ℕ, a (q+1)*z^(q+(p+1))) ≤ z^(p+1)*(1-z)⁻¹ := by
    rw [← hgeo.tsum_eq]
    apply ht.tsum_le_tsum _ hgeo.summable
    intro q
    calc
      a (q+1)*z^(q+(p+1)) ≤ 1*z^(q+(p+1)) :=
        mul_le_mul_of_nonneg_right (ha (q+1)).2 (pow_nonneg hz0 _)
      _ = z^(p+1)*z^q := by rw [pow_add]; ring
  have hpos : 0 ≤ ∑' q : ℕ, a (q+1)*z^(q+(p+1)) :=
    tsum_nonneg (fun q => mul_nonneg (ha (q+1)).1 (pow_nonneg hz0 _))
  rw [hrem, abs_of_nonneg hpos]
  apply hbound.trans
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by linarith : 0 < 1-z)).mpr
  nlinarith [mul_nonneg (pow_nonneg hz0 (p+1)) (show 0 ≤ 1-2*z by linarith)]

lemma weighted_power_remainder_isBigO (a : ℕ → ℝ) (ha : ∀ q, 0 ≤ a q ∧ a q ≤ 1)
    (p : ℕ) :
    (fun z : ℝ => (∑' q : ℕ, a q*z^(q+p))-a 0*z^p) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z^(p+1)) := by
  apply IsBigO.of_bound 2
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with z hz0 hzh
  have hpp : 0 ≤ z^(p+1) := pow_nonneg hz0.le _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hpp] using
    weighted_power_remainder_bound a ha p z hz0.le hzh.le

end WP.V5.Stage1.CuspAllocation
