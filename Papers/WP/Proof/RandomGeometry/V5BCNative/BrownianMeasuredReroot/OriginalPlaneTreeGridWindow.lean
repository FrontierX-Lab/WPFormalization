import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridEmpirical
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTruncatedRate

/-! A bounded multiple of the number of mesh levels is enough for the
whole window. Each tree may assign its exceptional levels to different tests. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory WP.V5.Brownian.BC

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

def GridWitness (A k j N : ℕ) (M c p : ℝ) : Prop :=
  ∃ (F : Finset ℕ) (S : ℕ → ∀ m, Finset (PlaneLabelledTree m)),
    (F.card : ℝ) ≤ M * 2 ^ j ∧
    (∀ i ∈ F, BandBound (S i) N j M c p) ∧
    ∀ n, n + 1 ∈ window N → ∀ x : Input n, ∃ g : ℕ → ℕ,
      (∀ i < 2 ^ j, rayEvent A k j i n x → g i ∈ F ∧ x.1.1 ∈ S (g i) (n + 1)) ∧
      ∀ i < 2 ^ j, ∀ l < 2 ^ j, rayEvent A k j i n x → rayEvent A k j l n x →
        g i = g l → i = l

theorem grid_window {A k j N : ℕ} {M c p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : 0 < M) (hc : 0 ≤ c) (hc' : c < 1)
    (hn : 0 < N) (h : GridWitness A k j N M c p) :
    ∑ m ∈ window N, sizeMass m * rayProbability m A k j ≤
      (M * (4 * M ^ 2 * (M ^ p + M ^ 2))) * (c ^ p) ^ j / (N : ℝ) ^ 2 := by
  obtain ⟨F, S, hF, hS, hgrid⟩ := h
  let W (m i : ℕ) := sizeMass m * treeFrequency (S i m)
  have hu (m : ℕ) (hmem : m ∈ window N) :
      sizeMass m * rayProbability m A k j ≤ (∑ i ∈ F, W m i) / 2 ^ j := by
    obtain _ | n := m
    · have hbad := (Finset.mem_Ico.mp hmem).1
      exact ((show 0 < N ^ 4 by positivity).not_ge hbad).elim
    unfold W rayProbability
    rw [← mul_div_assoc, ← Finset.mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (raySum_le_grid F (fun i => S i (n + 1)) (hgrid n hmem))
      (by unfold sizeMass; positivity)) (by positivity)
  apply (Finset.sum_le_sum hu).trans
  rw [← Finset.sum_div, Finset.sum_comm]
  have hv := Finset.sum_le_sum (s := F) (fun i hi =>
    band_window (S i) hp hp' hm hc hc' hn (hS i hi))
  rw [Finset.sum_const, nsmul_eq_mul] at hv
  apply (div_le_div_of_nonneg_right hv (show 0 ≤ (2 : ℝ) ^ j by positivity)).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity))
    (by positivity)).trans
  field_simp
  exact le_rfl

theorem published_minimum_of_grid
    (h : ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k →
      ∃ M c p : ℝ, 0 < M ∧ 0 ≤ c ∧ c < 1 ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, GridWitness A k j N M c p) :
    PublishedBrownianMinimumDistanceLaw := by
  apply published_minimum_of_ray_windows
  intro A hA k hk
  obtain ⟨M, c, p, hm, hc, hc', hp, hp', h₀⟩ := h A hA k hk
  refine ⟨M * (4 * M ^ 2 * (M ^ p + M ^ 2)), c ^ p, by positivity, Real.rpow_lt_one hc hc' hp, ?_⟩
  filter_upwards [h₀] with j hj
  filter_upwards [hj, eventually_gt_atTop 0] with N hN hn
  exact grid_window hp.le hp' hm hc hc' hn hN

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
