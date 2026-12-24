import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCarrier.LocalData

/-! Every original finite side tree contains a real leaf. The active
infinite child therefore supplies infinitely many real graft leaves. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.RootForestGeometry

open Common VertexRoot WP.V5.Brownian.BC.Geometry FirstCut HeadBlob StarPrefixCarrier

private theorem finite_trace_has_leaf_extension (c : Code) (T : AngleTree)
    (p : List Bool) (label : ℝ) (h : trace c p = some (.finite T,label)) :
    ∃ suffix : List Bool, ∃ L : ℝ, trace c (p ++ suffix) = some (.finite .nil,L) := by
  induction T generalizing p label with
  | nil => exact ⟨[],label,by simpa using h⟩
  | node ab l r ih _ =>
    have hs : trace c (p ++ [false]) =
        some (.finite l,label + leftLabelIncrement ab.1 ab.2) := by
      rw [trace_append_one,h]
      rfl
    obtain ⟨suffix,L,hL⟩ := ih (p ++ [false]) _ hs
    exact ⟨false :: suffix,L,by simpa only [List.append_assoc,List.singleton_append] using hL⟩

private theorem infinite_actual_spine_leaves (w : Spine 0) :
    Infinite {v : RealChildVertex (.inr w) // IsLeaf (.inr w) v.val} := by
  classical
  let A := {v : RealChildVertex (.inr w) // IsLeaf (.inr w) v.val}
  let len (v : A) := (v.val.val.val.getD []).length
  by_contra h
  let : Finite A := not_infinite_iff_finite.mp h
  obtain ⟨n,hn⟩ := (Set.finite_range len).bddAbove
  obtain ⟨label,hlabel⟩ := nextState_side w n
  let p := spinePath w n ++ [(w.val n).1]
  have hp : trace (.inr w) p = some (.finite (decode (sideTree (w.val n)).1 (sideTree (w.val n)).2),
      spineRelativeLabel w n + label) := by
    unfold p
    rw [trace_append_one,trace_spinePath]
    simp only [Option.bind_some,hlabel,Option.map_some]
  obtain ⟨suffix,L,hL⟩ := finite_trace_has_leaf_extension (.inr w) _ p _ hp
  have hValid : ValidAddress (.inr w) (p ++ suffix) := by rw [ValidAddress,hL]; rfl
  let v : RealChildVertex (.inr w) := ⟨addressVertex _ (p ++ suffix) hValid,by intro hs; cases hs⟩
  have hLeaf : IsLeaf (.inr w) v.val := by
    change (trace (.inr w) (p ++ suffix)).bind (fun q => nodeAngles (.inr w) q.1) = none
    rw [hL]
    rfl
  have hLen := hn (Set.mem_range_self (f := len) (⟨v,hLeaf⟩ : A))
  change (p ++ suffix).length ≤ n at hLen
  simp only [p,List.length_append,List.length_singleton,spinePath_length] at hLen
  omega

/-- Infinitely many original leaf triangles of the literal infinite graft,
including one arbitrarily far along the actual attached child. -/
theorem actual_infinite_graft_has_infinite_leaves (d : InfiniteStarSeed) :
    Infinite {v : GraftVertex (infiniteGraftedData d) // graftLeaf (infiniteGraftedData d) v} := by
  let g := infiniteGraftedData d
  let w := halfSpineGeometry d.2.2.2.2
  have hc : g.children d.2.2.1 = (.inr w : Code) := childrenFamily_active d _
  let := infinite_actual_spine_leaves w
  let f (v : {v : RealChildVertex (.inr w) // IsLeaf (.inr w) v.val}) :
      {u : GraftVertex g // graftLeaf g u} :=
    ⟨childIn g d.2.2.1 (.inr w) hc v.val, (leaf_childIn g _ _ hc v.val).mpr v.property⟩
  exact Infinite.of_injective f (fun a b h => Subtype.ext
    (childIn_injective g _ _ hc (congrArg Subtype.val h)))

end WP.V5.Brownian.BC.RootForestGeometry
