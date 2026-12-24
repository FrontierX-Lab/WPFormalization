import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleLower
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthBalls

/-! A narrow crossing or a shallow global minimum forces a large metric ball. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Mark Visibility

theorem floor_site (t : Forest) (z : ℤ) (a : Site) (ha : a ∈ sites t z) :
    floorLabel t z ≤ a.2 := by
  induction t generalizing z a with
  | nil => rw [sites, List.mem_singleton] at ha; rw [ha]; exact le_rfl
  | node i l r hl hr =>
    rw [sites, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | h | h
    · exact floor_le _ _
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact (min_le_left _ _).trans (hl _ a ha)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact (min_le_right _ _).trans (hr _ a ha)

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "T" => originalPlaneSpatialTree q
local notation "L" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)

theorem floor_le_minimum : floorLabel (T) 0 ≤ (L).minimum := by
  obtain ⟨v, hv⟩ := (L).minimum_attained
  rw [← hv]
  refine floor_site (T) 0 v.val ?_
  rw [sites_eq]
  exact List.mem_append_left _ v.property

theorem shallow_count (H x : ℤ) {R : ℕ} (hR : 0 < R)
    (h : -x - 3 * R ≤ floorLabel (T) 0) :
    visible H R (T) x ≤ ballCount hm q none (scale m * (9 * R)) := by
  have he := visible_count_le hm q H R (-x)
  rw [neg_neg] at he
  let U := VisibleSet (L) (2 * m) 0 (2 * m) (-x) (-x + R)
  let S := ballSet hm q none (scale m * (9 * R))
  let e := pointIndexEquiv hm q
  have hm' := h.trans (floor_le_minimum hm q)
  have hf (v : U) : e.symm (some v.val) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold e
    rw [Equiv.apply_symm_apply, pointDist_comm, pointDist]
    apply mul_lt_mul_of_pos_left _ (scale_pos m)
    have hv : (L).label v.val ≤ -x + R := v.property.1
    have hh := (L).successorGraph_dist_point v.val
    have ht : ((L).successorGraph.dist (some v.val) none : ℤ) < 9 * R := by omega
    exact_mod_cast ht
  let f : U → S := fun v => ⟨_, hf v⟩
  have hi : Function.Injective f := by
    intro v w h
    have h' : e.symm (some v.val) = e.symm (some w.val) := congrArg Subtype.val h
    exact Subtype.ext (Option.some.inj (e.symm.injective h'))
  refine he.trans ?_
  change Nat.card U ≤ S.card
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hi

def blocked (x : ℤ) (R : ℕ) (t : Forest) : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (q : PlaneLabelledTree m), originalPlaneSpatialTree q = t →
    ∀ N ≤ R, ∀ s t : ℕ → ℕ, ¬CrossingBetweenCuts
      (originalPlaneLabelledTreeContour hm q).contour (2 * m) N (-x - 2 * R) (-x) s t

include hm in
theorem blocked_of_visible {H x : ℤ} {R u : ℕ} (hR : 0 < R)
    (h : 4 * u ≤ visible H R (T) x) (ho : ¬oversized R u q) :
    floorLabel (T) 0 < -x - 3 * R ∧ blocked x R (T) := by
  constructor
  · by_contra! hs
    exact ho ⟨hm, none, h.trans (shallow_count hm q H x hR hs)⟩
  intro n hn v hv N hN s t hc
  have he := congrArg BinaryTree.numNodes hv
  rw [original_size, original_size] at he
  subst n
  have hq := originalPlaneSpatialContour_input_injective m (a₁ := v) (a₂ := q)
    (congrArg (fun t => originalPlaneSpatialContour t 0) hv)
  subst v
  have hi := crossing_bounds_visible hm q H R hc
    (show (N : ℤ) + (-x + R) + -x - 2 * (-x - 2 * R) + 2 < 9 * (R : ℤ) by omega)
  rw [neg_neg] at hi
  push_cast at hi
  exact ho ⟨hm, _, h.trans hi⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
