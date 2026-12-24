import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepTrapCost

/-! A uniform numerical lower bound for the mass of traps when the
entrance is at least 4096 labels below the root. -/

noncomputable section
set_option autoImplicit false
open Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem deep_loss {x : ℤ} (hx : 3000000 ≤ x) (F : Finset Forest)
    (h : ∀ u ∈ F, floorLabel u 0 ≤ -(x + x / 10) ∧ ¬DeepTrap x u) :
    (∑ u ∈ F, treeWeight u) ≤ 1 / (2 * (x : ℝ) ^ 2) := by
  let H := (x - 4095).toNat
  have he : (H : ℤ) = x - 4095 := Int.toNat_of_nonneg (by omega)
  have hh : 0 < x / 10 := by omega
  have hc := rough_cost (D := x + x / 10) (b := x / 10) hh.le 4095 H (by omega) F (by
    intro u hu
    obtain ⟨hd, hn⟩ := h u hu
    refine ⟨hd, ?_⟩
    rw [show -((4095 : ℕ) : ℤ) - 1 = -4096 by omega,
      show -((4095 : ℕ) : ℤ) - H = -x by omega]
    exact deep_trap_needed hh hd hn)
  refine le_trans ?_ (hc.trans (deep_budget hx (by omega)))
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hit_nonneg _))

theorem deep_trap_mass_at {x : ℤ} (hx : 3000000 ≤ x) :
    ∃ F : Finset Forest, (∀ u ∈ F, DeepTrap x u) ∧
      5 / (2 * (x : ℝ) ^ 2) ≤ ∑ u ∈ F, treeWeight u := by
  classical
  let P := fun u => floorLabel u 0 ≤ -(x + x / 10)
  have hi : 3 / (x : ℝ) ^ 2 < amount P := by
    rw [show amount P = hitMass (x + x / 10) by
      unfold P
      rw [amount_hit, zero_sub, neg_neg]]
    exact reserve hx
  obtain ⟨n, hn⟩ := ((selects_sum P).eventually (Ioi_mem_nhds hi)).exists
  let F := selects P n
  change 3 / (x : ℝ) ^ 2 < ∑ u ∈ F, treeWeight u at hn
  have hl := deep_loss hx (F.filter fun u => ¬ DeepTrap x u) (by
    intro u hu
    obtain ⟨hu, h₁⟩ := Finset.mem_filter.mp hu
    exact ⟨selects_spec (P := P) hu, h₁⟩)
  refine ⟨F.filter (DeepTrap x), fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not F (DeepTrap x)] at hn
  simp only [div_eq_mul_inv, mul_inv_rev] at hl hn ⊢
  linarith only [hl, hn]

theorem deep_trap_mass : ∀ᶠ x : ℤ in atTop, ∃ F : Finset Forest, (∀ u ∈ F, DeepTrap x u) ∧
    5 / (2 * (x : ℝ) ^ 2) ≤ ∑ u ∈ F, treeWeight u :=
  (eventually_ge_atTop 3000000).mono fun _ h => deep_trap_mass_at h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
