import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSuccessor

/-! The two sides of an original tree edge give a four-step closed walk
in the pointed successor graph, provided their contour occurrences have
opposite endpoints. The walk uses the actual first-lower-corner edges. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.CyclicLabelledContour

universe u

variable {V : Type u} (c : CyclicLabelledContour V)

/-- The target records the exact next corner, with `none` representing
the distinguished point for a minimum-label corner. -/
def IsSuccessorTarget (i : ℕ) : Option ℕ → Prop
  | none => c.label (c.corner i) = c.minimum
  | some j => c.IsSuccessorCorner i j

theorem exists_successorTarget (i : ℕ) : ∃ p, c.IsSuccessorTarget i p := by
  rcases eq_or_lt_of_le (c.minimum_le (c.corner i)) with h | h
  · exact ⟨none, h.symm⟩
  · obtain ⟨j, hj⟩ := c.exists_first_lower_corner i h
    exact ⟨some j, hj⟩

theorem successorTarget_down {i : ℕ} {p : Option ℕ} (h : c.IsSuccessorTarget i p) :
    c.Down (some (c.corner i)) (p.map c.corner) := by
  cases p with
  | none => exact h
  | some j =>
      obtain ⟨hij, hlabel, hfirst⟩ := h
      exact ⟨i, j, rfl, rfl, hij, hlabel, hfirst⟩

/-- If the contour returns to its starting label without going below
it, both starting positions have the same successor target. -/
theorem successorTarget_iff_of_prefix {i k : ℕ} (hik : i ≤ k)
    (heq : c.label (c.corner k) = c.label (c.corner i))
    (hprefix : ∀ l, i < l → l < k → c.label (c.corner i) ≤ c.label (c.corner l))
    (p : Option ℕ) : c.IsSuccessorTarget i p ↔ c.IsSuccessorTarget k p := by
  cases p with
  | none => simp only [IsSuccessorTarget, heq]
  | some j =>
      constructor
      · rintro ⟨hij, hj, hfirst⟩
        have hkj : k < j := by
          by_contra! hjk
          rcases eq_or_lt_of_le hjk with he | hl
          · rw [he] at hj
            omega
          · have h := hprefix j hij hl
            omega
        exact ⟨hkj, by omega, fun l hkl hlj => by
          rw [heq]
          exact hfirst l (hik.trans_lt hkl) hlj⟩
      · rintro ⟨hkj, hj, hfirst⟩
        refine ⟨hik.trans_lt hkj, by omega, ?_⟩
        intro l hil hlj
        rcases lt_trichotomy l k with hl | hl | hl
        · exact hprefix l hil hl
        · rw [hl, heq]
        · rw [← heq]
          exact hfirst l hl hlj

/-- A unit fall reaches the successor at the next corner. -/
theorem successorCorner_of_unit_fall (i : ℕ)
    (h : c.label (c.corner (i + 1)) + 1 = c.label (c.corner i)) :
    c.IsSuccessorCorner i (i + 1) := by
  refine ⟨by omega, h, ?_⟩
  intro k hik hki
  omega

/-- A level step preserves the first successor target. -/
theorem successorTarget_iff_of_level_step (i : ℕ) (p : Option ℕ)
    (h : c.label (c.corner (i + 1)) = c.label (c.corner i)) :
    c.IsSuccessorTarget i p ↔ c.IsSuccessorTarget (i + 1) p := by
  refine c.successorTarget_iff_of_prefix (by omega) h ?_ p
  intro l hil hli
  omega

/-- After a unit rise, the successor of the higher corner is the first
return to the lower label. Its next successor is the lower corner's
original target. -/
theorem successorTarget_iff_after_unit_rise {i k : ℕ}
    (h : c.label (c.corner (i + 1)) = c.label (c.corner i) + 1)
    (hk : c.IsSuccessorCorner (i + 1) k) (p : Option ℕ) :
    c.IsSuccessorTarget i p ↔ c.IsSuccessorTarget k p := by
  obtain ⟨hik, hlabel, hfirst⟩ := hk
  refine c.successorTarget_iff_of_prefix (by omega) (by omega) ?_ p
  intro l hil hlk
  rcases eq_or_lt_of_le (show i + 1 ≤ l by omega) with hli | hli
  · rw [← hli]
    omega
  · have hle := hfirst l hli hlk
    omega

/-- Walk along the successor edges on one side of a contour traversal of
a tree edge. The path length is two plus the oriented label difference. -/
theorem exists_successor_walk_along_contour_side (i : ℕ)
    (hrise : c.label (c.corner (i + 1)) ≤ c.label (c.corner i) + 1) :
    ∃ walk : c.successorGraph.Walk (some (c.corner i)) (some (c.corner (i + 1))),
      (walk.length : ℤ) = 2 + c.label (c.corner (i + 1)) - c.label (c.corner i) := by
  have hfall := c.label_step i
  rcases lt_trichotomy (c.label (c.corner (i + 1))) (c.label (c.corner i)) with h | h | h
  · have hs := c.successorCorner_of_unit_fall i (by omega)
    have hdown := c.successorTarget_down (show c.IsSuccessorTarget i (some (i + 1)) from hs)
    let walk : c.successorGraph.Walk (some (c.corner i)) (some (c.corner (i + 1))) :=
      .cons (Or.inl hdown) .nil
    refine ⟨walk, ?_⟩
    change (1 : ℤ) = _
    omega
  · obtain ⟨p, hp⟩ := c.exists_successorTarget (i + 1)
    have hpi := (c.successorTarget_iff_of_level_step i p h).mpr hp
    let walk : c.successorGraph.Walk (some (c.corner i)) (some (c.corner (i + 1))) :=
      .cons (Or.inl (c.successorTarget_down hpi)) (.cons (Or.inr (c.successorTarget_down hp)) .nil)
    refine ⟨walk, ?_⟩
    change (2 : ℤ) = _
    omega
  · have heq : c.label (c.corner (i + 1)) = c.label (c.corner i) + 1 := by omega
    have hminimum := c.minimum_le (c.corner i)
    obtain ⟨k, hk⟩ := c.exists_first_lower_corner (i + 1) (by omega)
    obtain ⟨p, hp⟩ := c.exists_successorTarget k
    have hpi := (c.successorTarget_iff_after_unit_rise heq hk p).mpr hp
    have hdown := c.successorTarget_down (show c.IsSuccessorTarget (i + 1) (some k) from hk)
    let walk : c.successorGraph.Walk (some (c.corner i)) (some (c.corner (i + 1))) :=
      .cons (Or.inl (c.successorTarget_down hpi))
        (.cons (Or.inr (c.successorTarget_down hp)) (.cons (Or.inr hdown) .nil))
    refine ⟨walk, ?_⟩
    change (3 : ℤ) = _
    omega

/-- Two occurrences of an original edge with opposite contour endpoints
bound a closed walk of length four in the successor graph. The endpoint
equalities are supplied by the original contour tracking the same edge
in both directions. -/
theorem exists_four_step_boundary_of_reversed_edge (i j : ℕ)
    (hstart : c.corner j = c.corner (i + 1)) (hend : c.corner (j + 1) = c.corner i) :
    ∃ (out : c.successorGraph.Walk (some (c.corner i)) (some (c.corner (i + 1))))
      (back : c.successorGraph.Walk (some (c.corner (i + 1))) (some (c.corner i))),
      (out.length : ℤ) = 2 + c.label (c.corner (i + 1)) - c.label (c.corner i) ∧
      (back.length : ℤ) = 2 + c.label (c.corner i) - c.label (c.corner (i + 1)) ∧
      (out.append back).length = 4 := by
  have hriseI : c.label (c.corner (i + 1)) ≤ c.label (c.corner i) + 1 := by
    simpa only [hstart, hend] using c.label_step j
  have hriseJ : c.label (c.corner (j + 1)) ≤ c.label (c.corner j) + 1 := by
    simpa only [hstart, hend] using c.label_step i
  obtain ⟨out, hout⟩ := c.exists_successor_walk_along_contour_side i hriseI
  obtain ⟨rev, hrev⟩ := c.exists_successor_walk_along_contour_side j hriseJ
  let back : c.successorGraph.Walk (some (c.corner (i + 1))) (some (c.corner i)) :=
    rev.copy (congrArg some hstart) (congrArg some hend)
  have hback : (back.length : ℤ) = 2 + c.label (c.corner i) - c.label (c.corner (i + 1)) := by
    have hcopy : back.length = rev.length := by
      simp [back]
    rw [hcopy]
    simpa only [hstart, hend] using hrev
  refine ⟨out, back, hout, hback, ?_⟩
  rw [SimpleGraph.Walk.length_append]
  omega

end WP.V5.Brownian.MeasuredReroot.CyclicLabelledContour
