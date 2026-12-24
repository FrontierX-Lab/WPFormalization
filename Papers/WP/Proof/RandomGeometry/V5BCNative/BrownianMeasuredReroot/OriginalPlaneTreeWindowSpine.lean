import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineDecay

/-! A critical spine estimate in each window gives a single subsequence of
uniform labelled trees on which all fixed localization estimates remain valid. -/

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

theorem window_survival_decay (S : ∀ n, Finset (PlaneLabelledTree n)) (C : Finset ℕ)
    (Q : ℤ → Forest → Prop) {p : ℝ} {L x : ℤ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L) (hx : 0 ≤ x)
    (hQ : ∀ y : ℤ, L < y → ∀ n, restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2)
    (hs : ∀ n ∈ C, ∀ t ∈ S n, survives Q L (originalPlaneSpatialTree t) x) :
    ∑ n ∈ C, sizeMass n * treeFrequency (S n) ≤
      4 / (((x : ℝ) + 1) * (x + 2)) * (((L : ℝ) + 1) / (x + 1)) ^ p := by
  rw [tree_window S C (fun t => survives Q L t x) hs]
  exact survival_decay Q hp hp' hL hQ _ hx

private theorem scale_decay {p M c : ℝ} {L x : ℤ} {N j : ℕ}
    (hp : 0 ≤ p) (hm : 0 < M) (hc : 0 ≤ c) (hL : 0 ≤ L) (hx : 0 ≤ x) (hn : 0 < N)
    (hsize : (N : ℝ) ≤ M * (x + 1))
    (hr : ((L : ℝ) + 1) / (x + 1) ≤ M * c ^ j) :
    4 / (((x : ℝ) + 1) * (x + 2)) * (((L : ℝ) + 1) / (x + 1)) ^ p ≤
      4 * M ^ 2 * M ^ p * (c ^ p) ^ j / (N : ℝ) ^ 2 := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hl' : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : 4 / (((x : ℝ) + 1) * (x + 2)) ≤ 4 * M ^ 2 / (N : ℝ) ^ 2 := by
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ N by positivity) hsize 2
    field_simp
    nlinarith [mul_nonneg (sq_nonneg M) (show 0 ≤ (x : ℝ) + 1 by positivity)]
  refine le_trans (mul_le_mul h₁ (Real.rpow_le_rpow (by positivity) hr hp)
    (by positivity) (by positivity)) ?_
  rw [Real.mul_rpow hm.le (pow_nonneg hc _), ← Real.rpow_natCast_mul hc,
    mul_comm (j : ℝ) p, Real.rpow_mul_natCast hc]
  exact le_of_eq (by ring)

theorem window_spine_select (S : ℕ → ℕ → ℕ → ∀ n, Finset (PlaneLabelledTree n))
    (h : ∀ a k, ∃ M c p : ℝ, 0 < M ∧ 0 ≤ c ∧ c < 1 ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ (Q : ℤ → Forest → Prop) (x L : ℤ),
        0 ≤ x ∧ 0 ≤ L ∧ (N : ℝ) ≤ M * (x + 1) ∧
        ((L : ℝ) + 1) / (x + 1) ≤ M * c ^ j ∧
        (∀ y : ℤ, L < y → ∀ n, restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2) ∧
        ∀ n ∈ window N, ∀ t ∈ S a k j n, survives Q L (originalPlaneSpatialTree t) x) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ a k, ∃ K d : ℝ, 0 ≤ d ∧ d < 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop, treeFrequency (S a k j (φ n)) ≤ K * d ^ j := by
  refine weighted_window_select (fun n a k j => treeFrequency (S a k j n))
    (fun _ _ _ _ => by unfold treeFrequency; positivity) ?_
  intro a k
  obtain ⟨M, c, p, hm, hc, hc', hp, hp', h⟩ := h a k
  refine ⟨4 * M ^ 2 * M ^ p, c ^ p, by positivity, Real.rpow_lt_one hc hc' hp, ?_⟩
  filter_upwards [h] with j hj
  filter_upwards [hj, eventually_gt_atTop 0] with N hn hN
  obtain ⟨Q, x, L, hx, hl, hsize, hr, hQ, hS⟩ := hn
  exact (window_survival_decay (S a k j) (window N) Q hp.le hp' hl hx hQ hS).trans
    (scale_decay hp.le hm hc hl hx hN hsize hr)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
