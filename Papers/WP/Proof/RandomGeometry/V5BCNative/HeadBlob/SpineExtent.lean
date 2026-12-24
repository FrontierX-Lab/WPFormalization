import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.FiniteTrace

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry VertexRoot FirstCut Common Set

theorem nextState_side (w : Spine 0) (i : ℕ) :
    ∃ L : ℝ, nextState (.inr w) (w.val i).1 (.spine i) =
      some (.finite (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2),L) := by
  cases hb : (w.val i).1 <;> simp [nextState,spineAngles,hb]

theorem finite_spine_side_addresses (w : Spine 0) (i : ℕ) :
    Set.Finite {p : List Bool | ValidAddress (.inr w)
      ((spinePath w i ++ [(w.val i).1]) ++ p)} := by
  obtain ⟨L,hL⟩ := nextState_side w i
  apply finite_valid_descendants (.inr w) _ (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2) (spineRelativeLabel w i + L)
  rw [trace_append_one,trace_spinePath]
  simp only [Option.bind_some,hL,Option.map_some]

theorem prefix_sibling_dichotomy (a p : List Bool) (b : Bool)
    (ha : a.IsPrefix p) (hb : ¬ (a ++ [b]).IsPrefix p) :
    p = a ∨ ∃ r : List Bool, p = (a ++ [!b]) ++ r := by
  rcases ha with ⟨r,rfl⟩
  cases r with
  | nil => exact Or.inl (List.append_nil a)
  | cons d r =>
    right
    have hdb : d ≠ b := by
      intro he
      subst d
      exact hb ⟨r,by simp⟩
    have hd : d = !b := by cases d <;> cases b <;> simp_all
    exact ⟨r,by simp [hd]⟩

/-- Outside a fixed spine child there are only the earlier spine vertices
and the complete original finite side trees. This statement includes all
side-tree vertices, with no bound imposed on their individual sizes. -/
theorem finite_spine_outside_addresses (w : Spine 0) (n : ℕ) :
    Set.Finite {p : List Bool | ValidAddress (.inr w) p ∧
      ¬ (spinePath w n).IsPrefix p} := by
  induction n with
  | zero =>
    apply Set.finite_empty.subset
    intro p hp
    exact False.elim (hp.2 (by simp [spinePath_zero]))
  | succ n ih =>
    have hs := (finite_spine_side_addresses w n).image
      (fun r => (spinePath w n ++ [(w.val n).1]) ++ r)
    apply (ih.union ((Set.finite_singleton (spinePath w n)).union hs)).subset
    intro p hp
    by_cases hn : (spinePath w n).IsPrefix p
    · have hnp : ¬ (spinePath w n ++ [!(w.val n).1]).IsPrefix p := by
        simpa only [spinePath_succ] using hp.2
      rcases prefix_sibling_dichotomy (spinePath w n) p (!(w.val n).1) hn hnp with he | ⟨r,he⟩
      · exact Or.inr (Or.inl he)
      · apply Or.inr ∘ Or.inr
        refine ⟨r,?_,?_⟩
        · change ValidAddress (.inr w) ((spinePath w n ++ [(w.val n).1]) ++ r)
          have he' : p = (spinePath w n ++ [(w.val n).1]) ++ r := by
            simpa only [Bool.not_not] using he
          rw [← he']
          exact hp.1
        · simpa only [Bool.not_not] using he.symm
    · exact Or.inl ⟨hp.1,hn⟩

/-- The incoming root leaf is retained; it is the one additional address
`none` outside every descendant region. -/
theorem finite_spine_outside_vertices (w : Spine 0) (n : ℕ) :
    Set.Finite {v : Vertex (.inr w) | ¬ Below (.inr w) (spinePath w n) v} := by
  have hs := ((finite_spine_outside_addresses w n).image some).insert none
  apply (hs.preimage Subtype.val_injective.injOn).subset
  intro v hv
  change v.val ∈ insert none (some '' {p : List Bool | ValidAddress (.inr w) p ∧
    ¬ (spinePath w n).IsPrefix p})
  cases he : v.val with
  | none => exact Or.inl rfl
  | some p =>
    right
    refine ⟨p,?_,rfl⟩
    refine ⟨?_,fun hp => hv ⟨p,he,hp⟩⟩
    have h := v.property
    simpa only [he] using h

end WP.V5.Brownian.BC.HeadBlob
