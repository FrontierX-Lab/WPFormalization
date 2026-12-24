import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentSparse

/-! A geometric upper bound for a single grid position suffices. Both
the first descent and the independent mark are in the original finite graph. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.V5.Brownian.BC
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

def singleSiteRate : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ (B : ℕ) (K c : ℝ), 0 ≤ K ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ g ∈ gridSet A k j N,
      ∑ m ∈ window N, sizeMass m * treeFrequency (remoteTrees A k j N B g m) ≤
        K * c ^ j / (N : ℝ) ^ 2

theorem remote_window {A k j N B : ℕ} {K c τ : ℝ}
    (ha : 0 < A) (hn : 0 < N) (hj : k ≤ j) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hτ : 3 / 2 ≤ τ)
    (h : ∀ g ∈ gridSet A k j N, ∑ m ∈ window N, sizeMass m *
        treeFrequency (remoteTrees A k j N B g m) ≤ K * c ^ j / (N : ℝ) ^ 2) :
    ∑ m ∈ window N, sizeMass m * descentProbability m A k j B (5 * τ ^ j) ≤
      129 * A ^ 2 * K * (2 * c / τ) ^ j / (N : ℝ) ^ 2 := by
  let F := gridSet A k j N
  let W (g m : ℕ) := sizeMass m * treeFrequency (remoteTrees A k j N B g m)
  have hu (m : ℕ) (hm : m ∈ window N) :
      τ ^ j * (sizeMass m * descentProbability m A k j B (5 * τ ^ j)) ≤
        ∑ g ∈ F, W g m := by
    obtain _ | n := m
    · exact ((show 0 < N ^ 4 by positivity).not_ge (Finset.mem_Ico.mp hm).1).elim
    unfold W
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (descent_probability_count ha hn hj hm B hτ)
      (by unfold sizeMass; positivity)
  have h₀ : 0 < τ := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos h₀ j)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hh : (F.card : ℝ) ≤ 129 * A ^ 2 * 2 ^ j := by
    have h' : F.card ≤ 129 * A ^ 2 * 2 ^ j := by
      unfold F gridSet
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact_mod_cast h'
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  rw [div_pow, mul_pow]
  field_simp

theorem published_minimum_of_single_site (h : singleSiteRate) :
    PublishedBrownianMinimumDistanceLaw := by
  apply published_minimum_of_descent_windows
  intro A hA k hk
  obtain ⟨B, K, c, hK, hc, hc', hh⟩ := h A hA k hk
  let τ := max (3 / 2) (1 + c)
  have hτ : 3 / 2 ≤ τ := le_max_left _ _
  have ht : 0 < τ := by linarith
  have ht' : τ < 2 := max_lt (by norm_num) (by linarith)
  have hlt : 2 * c / τ < 1 :=
    (div_lt_one ht).mpr ((show 2 * c < 1 + c by linarith).trans_le (le_max_right _ _))
  refine ⟨fun _ => B, 5, τ, 129 * A ^ 2 * K, 2 * c / τ, ht, ht', by positivity, hlt, ?_⟩
  filter_upwards [hh, eventually_ge_atTop k] with j hj hkj
  filter_upwards [hj, eventually_gt_atTop 0] with N hN hn
  exact remote_window hA hn hkj hK hc hτ hN

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
