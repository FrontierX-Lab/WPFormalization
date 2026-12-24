import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowCrossing
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallVertices

/-! A low crossing forces a ball in the original finite metric with at
least as many vertices as the visible subset. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

open Mark

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "L" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)

private theorem visible_ballCount_of_dist {B left right : ℕ} {high top R : ℤ} (i : ℕ)
    (h : ∀ v ∈ VisibleSet (L) B left right high top,
      ((L).successorGraph.dist (some ((L).corner i)) (some v) : ℤ) < R) :
    Nat.card (VisibleSet (L) B left right high top) ≤
      ballCount hm q (some ((L).corner i)) (scale m * R) := by
  let U := VisibleSet (L) B left right high top
  let S := ballSet hm q (some ((L).corner i)) (scale m * R)
  let e := pointIndexEquiv hm q
  have he (v : U) : e.symm (some v.val) ∈ S := by
    unfold S
    rw [ballSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold e
    rw [Equiv.apply_symm_apply, pointDist]
    apply mul_lt_mul_of_pos_left _ (scale_pos m)
    exact_mod_cast h _ v.property
  let f : U → S := fun v => ⟨_, he v⟩
  have hi : Function.Injective f := by
    intro v w hv
    have h' : e.symm (some v.val) = e.symm (some w.val) := congrArg Subtype.val hv
    exact Subtype.ext (Option.some.inj (e.symm.injective h'))
  change Nat.card U ≤ S.card
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hi

theorem visible_ballCount {B left right N : ℕ} {low high top R : ℤ} {s t : ℕ → ℕ}
    (h : LowCrossing (L) B left right N low high s t)
    (hr : (N : ℤ) + top - low < R) :
    Nat.card (VisibleSet (L) B left right high top) ≤
      ballCount hm q (some ((L).corner (s 0))) (scale m * R) := by
  exact visible_ballCount_of_dist hm q (s 0) fun _ hv => (visible_dist h hv).trans_lt hr

def CrossingBetweenCuts {V : Type} (c : CyclicLabelledContour V)
    (B N : ℕ) (low high : ℤ) (s t : ℕ → ℕ) : Prop :=
  LowCrossing c B (s 0) (t N) N low high s t ∧
    (∀ j ≤ s 0, low ≤ c.label (c.corner j)) ∧
    (∀ j, t N ≤ j → j ≤ B → low ≤ c.label (c.corner j))

private theorem arc_bound {V : Type} (c : CyclicLabelledContour V)
    {i j : ℕ} {low : ℤ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k ≤ j → low ≤ c.label (c.corner k)) :
    (c.successorGraph.dist (some (c.corner i)) (some (c.corner j)) : ℤ) ≤
      c.label (c.corner i) + c.label (c.corner j) - 2 * low + 2 := by
  obtain ⟨l, hl, he⟩ := Finset.exists_min_image (Finset.Icc i j)
    (fun k => c.label (c.corner k)) ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
  have h₁ := c.successorGraph_dist_le_arc i j hij _ (c.minimum_le (c.corner l))
    (fun k hk hk' => he k (Finset.mem_Icc.mpr ⟨hk, hk'⟩))
  have h₂ := h _ (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
  omega

theorem visible_cut_dist {B N : ℕ} {low high top : ℤ} {s t : ℕ → ℕ}
    (h : CrossingBetweenCuts (L) B N low high s t)
    {v} (hv : v ∈ VisibleSet (L) B 0 B high top) :
    ((L).successorGraph.dist (some ((L).corner (s 0))) (some v) : ℤ) ≤
      N + top + high - 2 * low + 2 := by
  obtain ⟨hv, k, _, hk, rfl, he⟩ := hv
  obtain ⟨_, _, _, h₀, h₁⟩ := h.1.2.2.1 0 (Nat.zero_le _)
  by_cases hl : k ≤ s 0
  · have ha := arc_bound (L) hl (fun j _ hj => h.2.1 j hj)
    rw [SimpleGraph.dist_comm] at ha
    omega
  by_cases hr : t N ≤ k
  · have ha := arc_bound (L) hr (fun j hj hj' => h.2.2 j hj (hj'.trans hk))
    have ht := (originalPlaneLabelledTreeContour hm q).repointed_successorGraph_connected
    have hu : (L).successorGraph.dist (some ((L).corner (s 0))) (some ((L).corner k)) ≤
        (L).successorGraph.dist (some ((L).corner (s 0))) (some ((L).corner (t N))) +
        (L).successorGraph.dist (some ((L).corner (t N))) (some ((L).corner k)) :=
      ht.dist_triangle
    obtain ⟨p, hp⟩ := crossing_walk h.1 N le_rfl
    have hs := (L).successorGraph.dist_le p
    obtain ⟨_, _, hst, _, hb⟩ := h.1.2.2.1 N le_rfl
    rw [hp, hst] at hs
    rw [hst] at hb
    omega
  have hg := visible_dist h.1 (v := (L).corner k) (top := top)
    ⟨hv, k, le_of_not_ge hl, le_of_not_ge hr, rfl, he⟩
  omega

theorem visible_cut_ballCount {B N : ℕ} {low high top R : ℤ} {s t : ℕ → ℕ}
    (h : CrossingBetweenCuts (L) B N low high s t)
    (hr : (N : ℤ) + top + high - 2 * low + 2 < R) :
    Nat.card (VisibleSet (L) B 0 B high top) ≤
      ballCount hm q (some ((L).corner (s 0))) (scale m * R) := by
  exact visible_ballCount_of_dist hm q (s 0) fun _ hv =>
    (visible_cut_dist hm q h hv).trans_lt hr

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
