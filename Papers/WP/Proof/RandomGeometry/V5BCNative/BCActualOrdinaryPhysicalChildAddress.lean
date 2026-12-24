import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPreorderHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.BoundaryPayload.FiniteTrace

/-! Each genuine ordinary black child occupies its exact positional
address in the full original binary angle tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot HeadBlob FirstCut BoundaryPayload FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

/-- The path from the actual ordinary component root to its actual
black child, through the retained original cubic cells. -/
def ordinaryRootBlackChildAddress (r : OrdinaryRootForest)
    (j : OrdinaryRootBlackSlot r.1.1 r.1.2) : List Bool :=
  nodeAddress r.1.1 (embedLeafNode r.1.1 j.val)

/-- Descending the original physical address and then an in-child address
is precisely the concatenated original physical descent. -/
theorem ordinary_physical_treeAfter_append {T U : AngleTree} {p : List Bool}
    (h : treeAfter T p = some U) (q : List Bool) : treeAfter T (p ++ q) = treeAfter U q := by
  simp only [treeAfter,List.foldl_append] at h ⊢
  rw [h]

private theorem actual_graft_child_at_original_address (s : Shape) (x : Coordinates s)
    (t : LeafNodeIndex s → Shape) (y : ∀ j, Coordinates (t j)) (i : LeafNodeIndex s) :
    treeAfter (decode (graftLeafShapes s t) ((splitGraftedLeaves s t).symm (x,y)))
      (nodeAddress s (embedLeafNode s i)) = some (decode (t i) (y i)) := by
  let A : FiniteTree := ⟨graftLeafShapes s t,(splitGraftedLeaves s t).symm (x,y)⟩
  let R : FiniteTree := ⟨s,x⟩
  let p := nodeAddress s (embedLeafNode s i)
  have hp : ValidAddress (.inl R) p :=
    (vertexIndexEquiv R (.inr (embedLeafNode s i))).property
  have h := traceFrom_filledAngleTree_leaf (.inl A) s x (fun j => decode (t j) (y j)) i 0
  change traceFrom (.inl A) (.finite (filledAngleTree s x (fun j => decode (t j) (y j))),0) p =
    (traceFrom (.inl A) (.finite (decode s x),0) p).map _ at h
  rw [traceFrom_finite_sameCode (.inl A) (.inl R) (decode s x) 0 p,
    ← decode_splitGraftedLeaves_symm] at h
  change trace (.inl A) p = (trace (.inl R) p).map _ at h
  change treeAfter (decode A.1 A.2) p = _
  rw [← projectTraceTree_trace A]
  cases hTrace : trace (.inl R) p with
  | none => simp [ValidAddress,hTrace] at hp
  | some z =>
    rw [h,hTrace]
    rfl

/-- In the true strict ordinary source, the stored outgoing child is the
actual full binary subtree at its literal boundary-slot address. -/
theorem actual_ordinary_child_at_physical_address (t : StrictFiniteTree (Real.pi / 2)) :
    let r := ordinaryRootReadout t.val
    ∀ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
      treeAfter (decode t.val.1 t.val.2) (ordinaryRootBlackChildAddress r j) =
        some (decode (r.2.2 j).1 (r.2.2 j).2) := by
  obtain ⟨⟨s,x⟩,hStrict⟩ := t
  obtain ⟨⟨a,ha⟩,hFibre⟩ := actualOrdinaryFiniteGraftFibre_cover s x hStrict
  change graftLeafShapes a.skeleton a.children = s at ha
  subst s
  dsimp only
  have hRead : ordinaryRootReadout ⟨graftLeafShapes a.skeleton a.children,x⟩ =
      ordinaryRootReadoutAt (graftLeafShapes a.skeleton a.children) ⟨a,rfl⟩ x :=
    ordinaryRootReadout_eq_on_fibre _ ⟨a,rfl⟩ x hFibre
  rw [hRead]
  intro j
  let P := splitGraftedLeaves a.skeleton a.children
  have hGraft := actual_graft_child_at_original_address a.skeleton (P x).1 a.children (P x).2 j.val
  change treeAfter (decode (graftLeafShapes a.skeleton a.children) (P.symm (P x)))
    (nodeAddress a.skeleton (embedLeafNode a.skeleton j.val)) = _ at hGraft
  rw [P.symm_apply_apply] at hGraft
  exact hGraft

/-- A physically retained strict child is reached by at least one genuine
binary edge. Its ordinary ancestry step has positive physical length. -/
theorem actual_ordinary_child_physical_address_nonempty (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) :
    ordinaryRootBlackChildAddress (ordinaryRootReadout t.val.val) j ≠ [] := by
  intro h
  have hChild := actual_ordinary_child_at_physical_address t.val j
  rw [h] at hChild
  have hEq := Option.some.inj hChild
  have hSize := congrArg (fun U : AngleTree => U.numLeaves) hEq
  rw [native_decode_legacy,native_decode_legacy,WP.V5.BC.decode_numLeaves,
    WP.V5.BC.decode_numLeaves] at hSize
  have hLt := (ordinaryRootReadout_child_strict_and_size t j).2.2
  omega

private theorem ordinary_physical_node_address_exists (t : FiniteTree) (p : List Bool)
    (h : (treeAfter (decode t.1 t.2) p).isSome) : ∃ v : NodeIndex t.1, nodeAddress t.1 v = p := by
  have hV : ValidAddress (.inl t) p := by
    change (traceFrom (.inl t) (.finite (decode t.1 t.2),0) p).isSome
    rwa [traceFrom_finite_isSome]
  let v : Vertex (.inl t) := ⟨some p,hV⟩
  obtain ⟨j,hj⟩ := (vertexIndexEquiv t).surjective v
  have he := congrArg Subtype.val hj
  cases j with
  | inl u => cases u; cases he
  | inr j => exact ⟨j,Option.some.inj he⟩

private theorem ordinary_physical_node_address_valid (t : FiniteTree) (j : NodeIndex t.1) :
    (treeAfter (decode t.1 t.2) (nodeAddress t.1 j)).isSome := by
  have h := (vertexIndexEquiv t (.inr j)).property
  change (traceFrom (.inl t) (.finite (decode t.1 t.2),0) (nodeAddress t.1 j)).isSome at h
  rwa [traceFrom_finite_isSome] at h

private theorem ordinary_nil_shape_address (s : Shape) (h : s = .nil) (j : NodeIndex s) :
    nodeAddress s j = [] := by
  subst s
  cases j
  rfl

/-- Every original binary contour address either lies in the actual root
patch or descends through a genuine original black child. -/
theorem actual_ordinary_physical_address_root_or_child (t : StrictFiniteTree (Real.pi / 2))
    (p : List Bool) (hp : (treeAfter (decode t.val.1 t.val.2) p).isSome) :
    let r := ordinaryRootReadout t.val
    (∃ v : NodeIndex r.1.1, nodeAddress r.1.1 v = p) ∨
      ∃ (j : OrdinaryRootBlackSlot r.1.1 r.1.2) (q : List Bool),
        p = ordinaryRootBlackChildAddress r j ++ q ∧
        (treeAfter (decode (r.2.2 j).1 (r.2.2 j).2) q).isSome := by
  obtain ⟨v,hv⟩ := ordinary_physical_node_address_exists t.val p hp
  obtain ⟨⟨s,x⟩,hStrict⟩ := t
  obtain ⟨⟨a,ha⟩,hFibre⟩ := actualOrdinaryFiniteGraftFibre_cover s x hStrict
  change graftLeafShapes a.skeleton a.children = s at ha
  subst s
  dsimp only
  have hRead : ordinaryRootReadout ⟨graftLeafShapes a.skeleton a.children,x⟩ =
      ordinaryRootReadoutAt (graftLeafShapes a.skeleton a.children) ⟨a,rfl⟩ x :=
    ordinaryRootReadout_eq_on_fibre _ ⟨a,rfl⟩ x hFibre
  rw [hRead]
  have hAddress := graftNodeIndexEquiv_address a.skeleton a.children v
  have he : nodeAddress (graftLeafShapes a.skeleton a.children) v = p := hv
  rw [he] at hAddress
  cases hTag : graftNodeIndexEquiv a.skeleton a.children v with
  | inl c =>
    rw [hTag] at hAddress
    exact Or.inl ⟨embedCubicNode a.skeleton c,hAddress.symm⟩
  | inr data =>
    obtain ⟨j,n⟩ := data
    rw [hTag] at hAddress
    by_cases hRed : a.red = some j
    · have hNil := a.redNil j hRed
      have hn := ordinary_nil_shape_address (a.children j) hNil n
      simp only [hn,List.append_nil] at hAddress
      exact Or.inl ⟨embedLeafNode a.skeleton j,hAddress.symm⟩
    · let b : OrdinaryRootBlackSlot a.skeleton a.red := ⟨j,hRed⟩
      let q := nodeAddress (a.children j) n
      refine Or.inr ⟨b,q,hAddress,?_⟩
      let y := (splitGraftedLeaves a.skeleton a.children x).2 j
      exact ordinary_physical_node_address_valid ⟨a.children j,y⟩ n

end WP.V5.Brownian.BC.OrdinaryOffspring
