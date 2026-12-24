import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryFiniteWordParsing

/-! An ordered word may retain a mark at each vertex. Its forest boundaries
are determined by projecting the marks to the arity of each vertex. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

variable {A : Type*}

/-- Read an ordered marked stream using its arity projection to keep track
of pending vertices. -/
def ReadsProjectedOffspringWord (arity : A → ℕ) (a : ℕ) (w : List A) (b : ℕ) : Prop :=
  ReadsOffspringWord a (w.map arity) b

/-- A completed marked forest splits into the prescribed initial and final
numbers of trees. All marks stay attached to their original vertices. -/
theorem ReadsProjectedOffspringWord.split {arity : A → ℕ} {a b : ℕ} {w : List A}
    (h : ReadsProjectedOffspringWord arity (a + b) w 0) :
    ∃ u v, w = u ++ v ∧ ReadsProjectedOffspringWord arity a u 0 ∧
      ReadsProjectedOffspringWord arity b v 0 := by
  obtain ⟨x, y, hEq, hX, hY⟩ := ReadsOffspringWord.split h
  refine ⟨w.take x.length, w.drop x.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · unfold ReadsProjectedOffspringWord
    rw [List.map_take, hEq, List.take_left]
    exact hX
  · unfold ReadsProjectedOffspringWord
    rw [List.map_drop, hEq, List.drop_left]
    exact hY

/-- The complete marked subtree words form an ordered forest of the
prescribed arity, whose flattening gives the original marked stream. -/
theorem ReadsProjectedOffspringWord.exists_forest {arity : A → ℕ} {a : ℕ} {w : List A}
    (h : ReadsProjectedOffspringWord arity a w 0) :
    ∃ forest : List (List A), forest.length = a ∧ forest.flatten = w ∧
      ∀ u ∈ forest, ReadsProjectedOffspringWord arity 1 u 0 := by
  induction a generalizing w with
  | zero =>
    have hNil : w.map arity = [] := ReadsOffspringWord.eq_nil_of_zero h
    have hw : w = [] := by simpa using hNil
    exact ⟨[], rfl, hw.symm, by simp⟩
  | succ a ih =>
    have h' : ReadsProjectedOffspringWord arity (1 + a) w 0 := by
      simpa [Nat.add_comm] using h
    obtain ⟨u, v, hEq, hU, hV⟩ := h'.split
    obtain ⟨forest, hLen, hFlat, hFor⟩ := ih hV
    refine ⟨u :: forest, by simp [hLen], by simp [hFlat, hEq], ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hU
    · exact hFor _ ht

private theorem ReadsProjectedOffspringWord.eq_of_append_eq {arity : A → ℕ} {a : ℕ}
    {x y u v : List A} (hx : ReadsProjectedOffspringWord arity a x 0)
    (hy : ReadsProjectedOffspringWord arity a y 0) (hEq : x ++ u = y ++ v) : x = y := by
  have hProjected : x.map arity ++ u.map arity = y.map arity ++ v.map arity := by
    simpa only [List.map_append] using congrArg (List.map arity) hEq
  have hWords := ReadsOffspringWord.eq_of_append_eq hx hy hProjected
  have hLen : y.length = x.length := by
    simpa only [List.length_map] using congrArg List.length hWords.symm
  have hTake := congrArg (List.take x.length) hEq
  simpa only [List.take_left, List.take_left' hLen] using hTake

/-- Marked words with complete arity projections have unique forest
boundaries and unique ordered child words. -/
theorem ordinaryCompletedProjectedForest_eq_of_flatten_eq {arity : A → ℕ} {f g : List (List A)}
    (hLen : f.length = g.length) (hFlat : f.flatten = g.flatten)
    (hF : ∀ w ∈ f, ReadsProjectedOffspringWord arity 1 w 0)
    (hG : ∀ w ∈ g, ReadsProjectedOffspringWord arity 1 w 0) : f = g := by
  induction f generalizing g with
  | nil => cases g <;> simp_all
  | cons x f ih =>
    cases g with
    | nil => simp at hLen
    | cons y g =>
      have hx := hF x List.mem_cons_self
      have hy := hG y List.mem_cons_self
      have hHead : x = y := hx.eq_of_append_eq hy hFlat
      subst y
      have hTail : f.flatten = g.flatten := List.append_cancel_left hFlat
      exact congrArg (List.cons x) (ih (by simpa using hLen) hTail
        (fun w hw => hF w (List.mem_cons_of_mem _ hw))
        (fun w hw => hG w (List.mem_cons_of_mem _ hw)))

end WP.V5.Brownian.BC.OrdinaryOffspring
