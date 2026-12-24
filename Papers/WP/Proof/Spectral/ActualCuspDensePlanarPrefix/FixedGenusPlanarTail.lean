import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedGenusAllAllocationMajorant
import Mathlib.Analysis.Normed.Group.Tannery

/-! Actual ALL-k tails at each fixed genus, uniformly in the prelimit cusp
count and physical length box. The tail tends to zero because the SAME
critical cap majorant is summable, not because fixed truncations are finite. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar

lemma critical_cap_majorant_nonneg (P : PsiTheory) (k : ℕ) :
    0 ≤ singleCapMajorant P 0 k := by
  unfold singleCapMajorant
  split_ifs with hk
  · have hw : 0 ≤ primitivePlanarWeight P k := by
      simpa only [show k - 2 + 2 = k by omega] using primitive_planar_weight_nonneg P (k - 2)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hw)
      (pow_nonneg Analysis.xCritical_pos_parameter.le _)
  · exact le_rfl

def criticalCapTail (P : PsiTheory) (K : ℕ) : ℝ :=
  ∑' k : ℕ, if K < k then singleCapMajorant P 0 k else 0

lemma critical_cap_tail_summable (P : PsiTheory) (K : ℕ) :
    Summable (fun k : ℕ => if K < k then singleCapMajorant P 0 k else 0) := by
  apply (single_cap_majorant_summable P 0).of_nonneg_of_le
  · intro k
    split_ifs <;> first | exact critical_cap_majorant_nonneg P k | exact le_rfl
  · intro k
    split_ifs
    · exact le_rfl
    · exact critical_cap_majorant_nonneg P k

lemma critical_cap_tail_nonneg (P : PsiTheory) (K : ℕ) : 0 ≤ criticalCapTail P K := by
  apply tsum_nonneg
  intro k
  split_ifs <;> first | exact critical_cap_majorant_nonneg P k | exact le_rfl

theorem critical_cap_tail_tendsto_zero (P : PsiTheory) :
    Tendsto (criticalCapTail P) atTop (𝓝 (0 : ℝ)) := by
  have hp (k : ℕ) : Tendsto (fun K : ℕ => if K < k then singleCapMajorant P 0 k else 0)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with K hK
    simp only [ite_eq_right (not_lt.mpr hK)]
  have hb : ∀ᶠ K : ℕ in atTop, ∀ k : ℕ,
      ‖if K < k then singleCapMajorant P 0 k else 0‖ ≤ singleCapMajorant P 0 k := by
    apply Eventually.of_forall
    intro K k
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (critical_cap_majorant_nonneg P k)]
    · simpa only [norm_zero] using critical_cap_majorant_nonneg P k
  change Tendsto (fun K : ℕ => ∑' k : ℕ,
    if K < k then singleCapMajorant P 0 k else 0) atTop (𝓝 (0 : ℝ))
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence (single_cap_majorant_summable P 0) hp hb

def planarAllocationTail (P : PsiTheory) (g n K : ℕ) (L : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    if K < k ∧ 2 ≤ k then planarAllocationDensity P g n k L / (n : ℝ) else 0

theorem fixed_genus_allocation_tail_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 2 ≤ g)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ K : ℕ, ∀ L ∈ Icc (0 : ℝ) L₀,
        0 ≤ planarAllocationTail P g n K L ∧
          planarAllocationTail P g n K L ≤ D * criticalCapTail P K := by
  obtain ⟨D, hD, N, hN, hb⟩ := fixed_genus_all_allocation_majorant P G g hg L₀ hL₀
  refine ⟨D, hD, N, hN, ?_⟩
  intro n hn K L hL
  have hnn : 0 ≤ planarAllocationTail P g n K L := by
    apply Finset.sum_nonneg
    intro k hk
    split_ifs with h
    · exact (hb n hn k h.2 (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) L hL).1
    · exact le_rfl
  refine ⟨hnn, ?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        D * (if K < k then singleCapMajorant P 0 k else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hK : K < k
      · by_cases hk2 : 2 ≤ k
        · simp only [ite_eq_left hK, hk2, and_true]
          exact (hb n hn k hk2
            (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) L hL).2
        · simp only [hK, hk2, and_false, ite_false, ite_true]
          exact mul_nonneg hD.le (critical_cap_majorant_nonneg P k)
      · simp only [hK, false_and, ite_false, mul_zero, le_refl]
    _ = D * (∑ k ∈ Finset.range (n + 1),
        if K < k then singleCapMajorant P 0 k else 0) := (Finset.mul_sum _ _ _).symm
    _ ≤ D * criticalCapTail P K := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply (critical_cap_tail_summable P K).sum_le_tsum
      intro k _
      split_ifs <;> first | exact critical_cap_majorant_nonneg P k | exact le_rfl

theorem fixed_genus_allocation_tail_uniformly_small (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 2 ≤ g)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ N : ℕ, ∀ eps : ℝ, 0 < eps → ∃ K : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ L ∈ Icc (0 : ℝ) L₀, planarAllocationTail P g n K L < eps := by
  obtain ⟨D, hD, N, _hN, hb⟩ := fixed_genus_allocation_tail_bound P G g hg L₀ hL₀
  refine ⟨N, ?_⟩
  intro eps heps
  have ht : Tendsto (fun K => D * criticalCapTail P K) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (critical_cap_tail_tendsto_zero P).const_mul D
  obtain ⟨K, hK⟩ := (ht.eventually (gt_mem_nhds heps)).exists
  refine ⟨K, ?_⟩
  intro n hn L hL
  exact (hb n hn K L hL).2.trans_lt hK

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
