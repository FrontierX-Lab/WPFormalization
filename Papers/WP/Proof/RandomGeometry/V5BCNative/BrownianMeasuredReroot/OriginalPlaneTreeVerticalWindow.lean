import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalLayer

/-! The simultaneous selection estimates the exceptional mesh probability
at one level and the loss of control at a possibly different precision. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann

def verticalProbability (m : ℕ) (A : ℝ) (k j B : ℕ) (T : ℝ) : ℝ :=
  empirical (m - 1) {x | ¬verticalMesh (m - 1) x A k j B T}

def verticalCost (m : ℕ) (A : ℝ) (k j B : ℕ) (T : ℝ) : ℝ :=
  verticalProbability m A k j B T + treeFrequency (uncontrolled (tolerance j) m)

theorem verticalProbability_nonneg (m : ℕ) (A : ℝ) (k j B : ℕ) (T : ℝ) :
    0 ≤ verticalProbability m A k j B T := ENNReal.toReal_nonneg

theorem verticalCost_nonneg (m : ℕ) (A : ℝ) (k j B : ℕ) (T : ℝ) :
    0 ≤ verticalCost m A k j B T :=
  add_nonneg (verticalProbability_nonneg _ _ _ _ _ _) (by unfold treeFrequency; positivity)

theorem empirical_union (n : ℕ) (s t : Set (Input n)) :
    empirical n (s ∪ t) ≤ empirical n s + empirical n t := by
  simp only [empirical_eq_card, Nat.card_coe_set_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ncard_union_le s t

theorem failure_combine {m : ℕ} (hm : 0 < m) {A : ℝ} {k j l : ℕ}
    (B : ℕ → ℕ) (T : ℕ → ℝ) :
    empirical (m - 1) {x | verticalFailure A k j (B j) (T j) l (m - 1) x} ≤
      verticalCost m A k j (B j) (T j) + verticalCost m A k l (B l) (T l) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let U := uncontrolled (tolerance l) (n + 1)
  let S : Set (Input n) := {x | ¬verticalMesh n x A k j (B j) (T j)}
  have hu : {x : Input n | verticalFailure A k j (B j) (T j) l n x} ⊆
      S ∪ {x | x.1.1 ∈ U} := by
    rintro x (hx | hx)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, hx⟩)
    · exact Or.inl hx
  refine ((empirical_mono _ hu).trans (empirical_union _ _ _)).trans ?_
  rw [tree_fraction]
  exact add_le_add (le_add_of_nonneg_right (by unfold treeFrequency; positivity))
    (le_add_of_nonneg_left (verticalProbability_nonneg _ _ _ _ _ _))

theorem vertical_cost_rate {A : ℝ} {k : ℕ} {B : ℕ → ℕ} {T τ K r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ window N, sizeMass m * verticalProbability m A k j (B j) (T * τ ^ j) ≤
        K * r ^ j / (N : ℝ) ^ 2) :
    ∃ L c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ window N, sizeMass m * verticalCost m A k j (B j) (T * τ ^ j) ≤
        L * c ^ j / (N : ℝ) ^ 2 := by
  let c := max r (1 / 2)
  have hc : 0 < c := lt_max_of_lt_right (by norm_num)
  refine ⟨max K 0 + 1, c, hc.le, max_lt hr' (by norm_num), ?_⟩
  filter_upwards [h] with j hj
  have he := uncontrolled_tendsto (tolerance_pos j)
  filter_upwards [hj, he.eventually (gt_mem_nhds (pow_pos hc j)), eventually_gt_atTop 0]
    with N hN hε hN'
  simp only [verticalCost, mul_add, Finset.sum_add_distrib, add_mul, one_mul, add_div]
  apply add_le_add
  · exact hN.trans (div_le_div_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hr (le_max_left _ _) _)
        (by positivity) (le_max_right _ _)) (by positivity))
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_of_lt hε

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
