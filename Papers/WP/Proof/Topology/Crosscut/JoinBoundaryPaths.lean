import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Linarith

/-! Splice two paths that enter a path-connected set at different boundary
points, preserving the actual set throughout the resulting open path. -/

open Set
open scoped unitInterval

namespace WP.Topology.DiskCrosscut

/-- A path into a domain can be prolonged through any interior path while
retaining its original entry point. -/
private theorem trans_entering_path {X : Type*} [TopologicalSpace X]
    {D : Set X} {a b c : X} (p : Path a b) (q : Path b c)
    (hp : ∀ t : unitInterval, 0 < t → p t ∈ D) (hq : ∀ t : unitInterval, q t ∈ D) :
    ∀ t : unitInterval, 0 < t → (p.trans q) t ∈ D := by
  intro t ht
  rw [Path.trans_apply]
  split_ifs
  · apply hp
    change 0 < 2 * (t : ℝ)
    exact mul_pos (by norm_num) ht
  · exact hq _

/-- Two prescribed one-sided endpoint paths can be spliced in the actual
path-connected region. Each point of the open interval stays in that region. -/
theorem exists_path_inside_between_accessible_endpoints
    {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsPathConnected D)
    {a b u v : X} (p : Path u a) (q : Path v b)
    (hp : ∀ t : unitInterval, 0 < t → p t ∈ D)
    (hq : ∀ t : unitInterval, 0 < t → q t ∈ D) :
    ∃ r : Path u v, ∀ t ∈ Ioo (0 : unitInterval) 1, r t ∈ D := by
  have ha : a ∈ D := p.target ▸ hp 1 zero_lt_one
  have hb : b ∈ D := q.target ▸ hq 1 zero_lt_one
  obtain ⟨s, hs⟩ := hD.joinedIn a ha b hb
  let p' := p.trans s
  refine ⟨p'.trans q.symm, ?_⟩
  intro t ht
  rw [Path.trans_apply]
  split_ifs
  · apply trans_entering_path p s hp hs
    change 0 < 2 * (t : ℝ)
    exact mul_pos (by norm_num) ht.1
  · rw [Path.symm_apply]
    apply hq
    change 0 < 1 - (2 * (t : ℝ) - 1)
    have ht' : (t : ℝ) < 1 := ht.2
    linarith

/-- The first half of an open interior path gives a one-sided entrance at
its source and ends at a point of the interior set. -/
theorem exists_entering_path_from_interior_path
    {X : Type*} [TopologicalSpace X] {D : Set X} {u v : X}
    (p : Path u v) (hp : ∀ t ∈ Ioo (0 : unitInterval) 1, p t ∈ D) :
    ∃ a ∈ D, ∃ r : Path u a, ∀ t : unitInterval, 0 < t → r t ∈ D := by
  let half (t : unitInterval) : unitInterval :=
    ⟨(t : ℝ) / 2, by have := t.property.1; positivity, by have := t.property.2; linarith⟩
  have hhalf : Continuous half := (continuous_subtype_val.div_const 2).subtype_mk _
  have h0 : half 0 = 0 := by
    apply Subtype.ext
    norm_num [half]
  have hInner (t : unitInterval) (ht : 0 < t) : half t ∈ Ioo (0 : unitInterval) 1 := by
    constructor
    · change 0 < (t : ℝ) / 2
      exact half_pos ht
    · change (t : ℝ) / 2 < 1
      have := t.property.2
      linarith
  refine ⟨p (half 1), hp (half 1) (hInner 1 zero_lt_one), ?_⟩
  let r : Path u (p (half 1)) :=
    ⟨⟨p ∘ half, p.continuous.comp hhalf⟩, by simpa only [Function.comp_apply, h0] using p.source, rfl⟩
  exact ⟨r, fun t ht => hp (half t) (hInner t ht)⟩

end WP.Topology.DiskCrosscut
