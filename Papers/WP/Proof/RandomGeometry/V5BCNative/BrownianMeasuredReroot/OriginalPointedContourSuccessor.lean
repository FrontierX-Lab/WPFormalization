import Mathlib.Algebra.Ring.Periodic
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false

/-! The successor graph of a labelled tree contour carries a distinguished
vertex below the minimum label. Its graph distance reads the exact shifted
tree label. Repeated corners at a tree vertex determine the same vertex of
the graph. -/

namespace WP.V5.Brownian.MeasuredReroot

universe u

/-- A traversal that returns to its initial corner and visits every tree
vertex. A downward step along the contour may lower the label by at most one. -/
structure CyclicLabelledContour (V : Type u) where
  size : ℕ
  size_pos : 0 < size
  corner : ℕ → V
  periodic : Function.Periodic corner size
  visits : Function.Surjective corner
  label : V → ℤ
  label_step : ∀ i, label (corner i) ≤ label (corner (i + 1)) + 1
  minimum : ℤ
  minimum_le : ∀ v, minimum ≤ label v
  minimum_attained : ∃ v, label v = minimum

namespace CyclicLabelledContour

variable {V : Type u} (c : CyclicLabelledContour V)

/-- Repeat a nonempty finite corner sequence, taking the minimum over its
actual vertex labels. The input inequality includes the wraparound step. -/
noncomputable def ofFiniteCorners (n : ℕ) (hn : 0 < n) (vertex : Fin n → V)
    (hvisit : Function.Surjective vertex) (label : V → ℤ)
    (hstep : ∀ i : Fin n,
      label (vertex i) ≤ label (vertex ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) + 1) :
    CyclicLabelledContour V := by
  let index (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩
  let labels : Finset ℤ := Finset.univ.image (label ∘ vertex)
  have hnlabels : labels.Nonempty :=
    ⟨label (vertex ⟨0, hn⟩), Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  refine {
    size := n
    size_pos := hn
    corner := vertex ∘ index
    periodic := ?_
    visits := ?_
    label := label
    label_step := ?_
    minimum := labels.min' hnlabels
    minimum_le := ?_
    minimum_attained := ?_ }
  · intro i
    exact congrArg vertex (Fin.ext (Nat.add_mod_right i n))
  · intro v
    obtain ⟨i, rfl⟩ := hvisit v
    exact ⟨i.val, congrArg vertex (Fin.ext (Nat.mod_eq_of_lt i.isLt))⟩
  · intro i
    have heq : (⟨((index i).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = index (i + 1) :=
      Fin.ext (Nat.mod_add_mod i n 1)
    simpa only [Function.comp_apply, heq] using hstep (index i)
  · intro v
    obtain ⟨i, rfl⟩ := hvisit v
    exact labels.min'_le _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (labels.min'_mem hnlabels)
    exact ⟨vertex i, hi⟩

private theorem corner_add_mul (i k : ℕ) : c.corner (i + c.size * k) = c.corner i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, c.periodic, ih]

private theorem exists_later_minimum (i : ℕ) :
    ∃ j, i ≤ j ∧ c.label (c.corner j) = c.minimum := by
  obtain ⟨v, hv⟩ := c.minimum_attained
  obtain ⟨j, rfl⟩ := c.visits v
  refine ⟨j + c.size * i, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right i c.size_pos
    omega
  · rw [c.corner_add_mul j i, hv]

/-- The first crossing of an attainable lower level hits that level exactly. -/
theorem exists_first_corner_at_level (i : ℕ) (level : ℤ) (hmin : c.minimum ≤ level)
    (hi : level < c.label (c.corner i)) :
    ∃ j, i < j ∧ c.label (c.corner j) = level ∧
      ∀ k, i ≤ k → k < j → level < c.label (c.corner k) := by
  classical
  let lower (j : ℕ) := i < j ∧ c.label (c.corner j) ≤ level
  have hex : ∃ j, lower j := by
    obtain ⟨j, hle, hj⟩ := c.exists_later_minimum i
    have hlow : c.label (c.corner j) ≤ level := hj ▸ hmin
    refine ⟨j, lt_of_le_of_ne hle ?_, hlow⟩
    intro h
    subst j
    exact (not_le_of_gt hi) hlow
  let j := Nat.find hex
  have hj : lower j := Nat.find_spec hex
  have hij := hj.1
  have hfirst (k : ℕ) (hik : i ≤ k) (hkj : k < j) : level < c.label (c.corner k) := by
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact hi
    · by_contra! h
      exact (not_le_of_gt hkj) (Nat.find_min' hex (show lower k from ⟨hlt, h⟩))
  have hprev := hfirst (j - 1) (by omega) (by omega)
  have hstep := c.label_step (j - 1)
  have hindex : j - 1 + 1 = j := by omega
  rw [hindex] at hstep
  refine ⟨j, hij, ?_, hfirst⟩
  have hle := hj.2
  omega

/-- In the unrolled traversal, the successor is the first later corner
whose label falls one below the starting label. -/
def IsSuccessorCorner (i j : ℕ) : Prop :=
  i < j ∧ c.label (c.corner j) + 1 = c.label (c.corner i) ∧
    ∀ k, i < k → k < j → c.label (c.corner i) ≤ c.label (c.corner k)

/-- The first smaller label after a corner above the global minimum is
exactly one lower, including when the search wraps around the traversal. -/
theorem exists_first_lower_corner (i : ℕ) (hi : c.minimum < c.label (c.corner i)) :
    ∃ j, c.IsSuccessorCorner i j := by
  obtain ⟨j, hij, hj, hfirst⟩ :=
    c.exists_first_corner_at_level i (c.label (c.corner i) - 1) (by omega) (by omega)
  refine ⟨j, hij, by omega, ?_⟩
  intro k hik hkj
  have h := hfirst k hik.le hkj
  omega

/-- One starting corner determines at most one later successor. -/
theorem successorCorner_unique {i j k : ℕ} (hj : c.IsSuccessorCorner i j)
    (hk : c.IsSuccessorCorner i k) : j = k := by
  obtain ⟨hij, hj, hbeforej⟩ := hj
  obtain ⟨hik, hk, hbeforek⟩ := hk
  rcases lt_trichotomy j k with h | h | h
  · have h := hbeforek j hij h
    omega
  · exact h
  · have h := hbeforej k hik h
    omega

/-- If a traversal segment ends at a minimum, successors starting in the
segment stay within it. This allows a cut at a minimum corner. -/
theorem successorCorner_le_later_minimum {i j k : ℕ} (h : c.IsSuccessorCorner i j)
    (hik : i < k) (hk : c.label (c.corner k) = c.minimum) : j ≤ k := by
  obtain ⟨_, hlabel, hbetween⟩ := h
  by_contra! hkj
  have hlo := c.minimum_le (c.corner j)
  have hhi := hbetween k hik hkj
  omega

/-- Successor chords have no strictly interleaved endpoints on the
unrolled traversal. Shared vertices and nested chords are allowed. -/
theorem successorCorners_noncrossing {i j k l : ℕ} (hij : c.IsSuccessorCorner i j)
    (hkl : c.IsSuccessorCorner k l) (hik : i < k) (hkj : k < j) : l ≤ j := by
  obtain ⟨_, hj, hbeforej⟩ := hij
  obtain ⟨_, _, hbeforel⟩ := hkl
  by_contra! hjl
  have hle := hbeforej k hik hkj
  have hle' := hbeforel j hkj hjl
  omega

/-- Label the distinguished point `none` one below the minimum. -/
def pointedLabel : Option V → ℤ
  | none => c.minimum - 1
  | some v => c.label v

/-- A directed edge from a corner to its first lower successor, or from
a minimum-label vertex to the distinguished point. -/
def Down : Option V → Option V → Prop
  | some u, some v =>
      ∃ i j, c.corner i = u ∧ c.corner j = v ∧ i < j ∧ c.label v + 1 = c.label u ∧
        ∀ k, i < k → k < j → c.label u ≤ c.label (c.corner k)
  | some u, none => c.label u = c.minimum
  | none, _ => False

theorem down_pointedLabel {x y : Option V} (h : c.Down x y) :
    c.pointedLabel y + 1 = c.pointedLabel x := by
  cases x with
  | none => exact False.elim h
  | some x =>
      cases y with
      | none =>
          change c.label x = c.minimum at h
          change c.minimum - 1 + 1 = c.label x
          omega
      | some y =>
          obtain ⟨_, _, _, _, _, heq, _⟩ := h
          exact heq

theorem exists_down (v : V) : ∃ y, c.Down (some v) y := by
  rcases eq_or_lt_of_le (c.minimum_le v) with h | h
  · exact ⟨none, h.symm⟩
  · obtain ⟨i, rfl⟩ := c.visits v
    obtain ⟨j, hij, hj, hfirst⟩ := c.exists_first_lower_corner i h
    exact ⟨some (c.corner j), i, j, rfl, rfl, hij, hj, hfirst⟩

/-- The graph forgets the orientation of the successor edges. -/
def successorGraph : SimpleGraph (Option V) where
  Adj x y := c.Down x y ∨ c.Down y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by
    have heq := c.down_pointedLabel (h.elim id id)
    omega⟩

private theorem pointedLabel_sub_le_walk_length {x y : Option V}
    (p : c.successorGraph.Walk x y) :
    c.pointedLabel x - c.pointedLabel y ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
      have hdir : c.Down u v ∨ c.Down v u := huv
      rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
      rcases hdir with h | h <;>
        have heq := c.down_pointedLabel h <;> omega

private theorem pointedLabel_ge_bottom (v : Option V) :
    c.pointedLabel none ≤ c.pointedLabel v := by
  cases v with
  | none => exact le_rfl
  | some v =>
      have hv := c.minimum_le v
      change c.minimum - 1 ≤ c.label v
      omega

private theorem exists_shortest_label_descent :
    ∀ (n : ℕ) (v : Option V), c.pointedLabel v - c.pointedLabel none = (n : ℤ) →
      ∃ p : c.successorGraph.Walk v none, p.length = n := by
  intro n
  induction n with
  | zero =>
      intro v h
      cases v with
      | none => exact ⟨.nil, rfl⟩
      | some v =>
          have hv := c.minimum_le v
          change c.label v - (c.minimum - 1) = 0 at h
          omega
  | succ n ih =>
      intro v h
      cases v with
      | none =>
          simp only [sub_self, Nat.cast_succ] at h
          omega
      | some v =>
          obtain ⟨w, hw⟩ := c.exists_down v
          have hstep := c.down_pointedLabel hw
          obtain ⟨p, hp⟩ := ih w (by omega)
          let q : c.successorGraph.Walk (some v) none := .cons (Or.inl hw) p
          refine ⟨q, ?_⟩
          change p.length + 1 = n + 1
          rw [hp]

/-- In the successor graph the distance from a tree vertex to the added
point is its label shifted by the actual global minimum and by one. -/
theorem successorGraph_dist_point (v : V) :
    (c.successorGraph.dist (some v) none : ℤ) = c.label v - c.minimum + 1 := by
  let m := c.pointedLabel (some v) - c.pointedLabel none
  have hm : 0 ≤ m := sub_nonneg.mpr (c.pointedLabel_ge_bottom (some v))
  have hn : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm).symm
  obtain ⟨p, hp⟩ := c.exists_shortest_label_descent m.toNat (some v) hn
  obtain ⟨q, hq⟩ := (show c.successorGraph.Reachable (some v) none from ⟨p⟩).exists_walk_length_eq_dist
  have hlo := c.pointedLabel_sub_le_walk_length q
  have hhi := c.successorGraph.dist_le p
  rw [hq] at hlo
  rw [hp] at hhi
  have hm' : m = c.label v - c.minimum + 1 := by
    change c.label v - (c.minimum - 1) = _
    omega
  change m ≤ _ at hlo
  omega

private theorem exists_walk_to_first_corner_at_level (i j : ℕ) (hij : i ≤ j)
    (hfirst : ∀ k, i ≤ k → k < j → c.label (c.corner j) < c.label (c.corner k)) :
    ∃ p : c.successorGraph.Walk (some (c.corner i)) (some (c.corner j)),
      (p.length : ℤ) = c.label (c.corner i) - c.label (c.corner j) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact ⟨.nil, by simp⟩
  have hilevel := hfirst i le_rfl hlt
  have himin := c.minimum_le (c.corner j)
  obtain ⟨k, hik, hk, hkfirst⟩ := c.exists_first_lower_corner i (by omega)
  have hkj : k ≤ j := by
    by_contra! hjk
    have h := hkfirst j hlt hjk
    omega
  obtain ⟨p, hp⟩ := exists_walk_to_first_corner_at_level k j hkj
    (fun a hka haj => hfirst a (hik.le.trans hka) haj)
  have hadj : c.successorGraph.Adj (some (c.corner i)) (some (c.corner k)) :=
    Or.inl ⟨i, k, rfl, rfl, hik, hk, hkfirst⟩
  refine ⟨.cons hadj p, ?_⟩
  rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
  omega
termination_by j - i
decreasing_by omega

/-- The graph distance is bounded by the contour-label expression on each
oriented arc. The endpoints descend to the same successor at the first
corner below the arc, or to the distinguished point if the arc attains the
global minimum. -/
theorem successorGraph_dist_le_arc (i j : ℕ) (hij : i ≤ j) (level : ℤ)
    (hmin : c.minimum ≤ level)
    (harc : ∀ k, i ≤ k → k ≤ j → level ≤ c.label (c.corner k)) :
    (c.successorGraph.dist (some (c.corner i)) (some (c.corner j)) : ℤ) ≤
      c.label (c.corner i) + c.label (c.corner j) - 2 * level + 2 := by
  rcases eq_or_lt_of_le hmin with h | h
  · rw [← h]
    have hi := c.successorGraph_dist_point (c.corner i)
    have hj := c.successorGraph_dist_point (c.corner j)
    obtain ⟨pi, _⟩ := c.exists_shortest_label_descent
      (c.pointedLabel (some (c.corner i)) - c.pointedLabel none).toNat (some (c.corner i))
      (Int.toNat_of_nonneg (sub_nonneg.mpr (c.pointedLabel_ge_bottom _))).symm
    obtain ⟨pj, _⟩ := c.exists_shortest_label_descent
      (c.pointedLabel (some (c.corner j)) - c.pointedLabel none).toNat (some (c.corner j))
      (Int.toNat_of_nonneg (sub_nonneg.mpr (c.pointedLabel_ge_bottom _))).symm
    have hreachi : c.successorGraph.Reachable (some (c.corner i)) none := ⟨pi⟩
    have hreachj : c.successorGraph.Reachable (some (c.corner j)) none := ⟨pj⟩
    obtain ⟨qi, hqi⟩ := hreachi.exists_walk_length_eq_dist
    obtain ⟨qj, hqj⟩ := hreachj.exists_walk_length_eq_dist
    have hd := c.successorGraph.dist_le (qi.append qj.reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hqi, hqj] at hd
    omega
  · have hi := harc i le_rfl hij
    obtain ⟨k, hik, hk, hkfirst⟩ :=
      c.exists_first_corner_at_level i (level - 1) (by omega) (by omega)
    have hjk : j < k := by
      by_contra! hkj
      have h := harc k hik.le hkj
      omega
    have hfirst (a : ℕ) (hia : i ≤ a) (hak : a < k) :
        c.label (c.corner k) < c.label (c.corner a) := by
      rw [hk]
      exact hkfirst a hia hak
    obtain ⟨pi, hpi⟩ := c.exists_walk_to_first_corner_at_level i k hik.le hfirst
    obtain ⟨pj, hpj⟩ := c.exists_walk_to_first_corner_at_level j k hjk.le
      (fun a hja hak => hfirst a (hij.trans hja) hak)
    have hd := c.successorGraph.dist_le (pi.append pj.reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hd
    omega

/-- Cutting the cyclic traversal at two fixed corners gives the usual
two-arc upper bound using the larger of the two arc minima. -/
theorem successorGraph_dist_le_two_arcs (i j : ℕ) (hij : i ≤ j)
    (hwrap : j ≤ i + c.size) (a b : ℤ) (ha : c.minimum ≤ a) (hb : c.minimum ≤ b)
    (harc : ∀ k, i ≤ k → k ≤ j → a ≤ c.label (c.corner k))
    (hrest : ∀ k, j ≤ k → k ≤ i + c.size → b ≤ c.label (c.corner k)) :
    (c.successorGraph.dist (some (c.corner i)) (some (c.corner j)) : ℤ) ≤
      c.label (c.corner i) + c.label (c.corner j) - 2 * max a b + 2 := by
  have hfirst := c.successorGraph_dist_le_arc i j hij a ha harc
  have hsecond := c.successorGraph_dist_le_arc j (i + c.size) hwrap b hb hrest
  rw [c.periodic, SimpleGraph.dist_comm (u := some (c.corner j))] at hsecond
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    omega
  · rwa [max_eq_left hba]

end CyclicLabelledContour

end WP.V5.Brownian.MeasuredReroot
