import Papers.WP.Proof.AlgebraicGeometry.ActualRationalSmoothTwoComponentScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedIntersection

/-! A nodal point lies on at most two distinct original irreducible components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.NodeIntersection
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineRigidity

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}


private theorem same_branch {A U : Scheme.{0}} (p : A ⟶ U)
    [IsClosedImmersion p] (h : ∀ x : A, IsDomain (A.presheaf.stalk x)) {u : U}
    {V W : Set U} (hv : V ∈ irreducibleComponents U) (hw : W ∈ irreducibleComponents U)
    (hu : u ∈ V) (hu' : u ∈ W) (a : V ⊆ Set.range p) (b : W ⊆ Set.range p) : V = W := by
  obtain ⟨v, rfl⟩ := a hu
  have := h v
  have hp := p.isClosedEmbedding.isEmbedding
  have he := actual_uniqueComponent_of_integralStalk v (p ⁻¹' V) (p ⁻¹' W)
    (component_preimage_of_embedding p hp _ hv a) (component_preimage_of_embedding p hp _ hw b)
    hu hu'
  rw [← Set.image_preimage_eq_of_subset a, ← Set.image_preimage_eq_of_subset b, he]

private theorem chart_two {U : Scheme.{0}} [IsNoetherian U]
    (f : U ⟶ X) [Etale f] (g : U ⟶ NodeModel K) [Etale g] (y : U)
    (A B C : IrreducibleComponent X) (ha : f y ∈ A.val) (hb : f y ∈ B.val) (hc : f y ∈ C.val) :
    A = B ∨ A = C ∨ B = C := by
  let L := pullback.fst g (affineLeft K)
  let R := pullback.fst g (affineRight K)
  obtain ⟨hl, hr⟩ := actualNode_cartesianBranchStalks_isDomain K g
  have he := actualNode_cartesianBranchCover K g
  have both (V : Set U) (hV : V ∈ irreducibleComponents U) :
      V ⊆ Set.range L ∨ V ⊆ Set.range R := by
    apply isPreirreducible_iff_isClosed_union_isClosed.mp hV.1.2 _ _
      L.isClosedEmbedding.isClosed_range R.isClosedEmbedding.isClosed_range
    exact he.symm ▸ Set.subset_univ _
  obtain ⟨P, hp, hy, hP⟩ := exists_component_subset_preimage_of_openMap
    f f.continuous f.isOpenMap A.val A.property y ha
  obtain ⟨Q, hq, hz, hQ⟩ := exists_component_subset_preimage_of_openMap
    f f.continuous f.isOpenMap B.val B.property y hb
  obtain ⟨T, ht, hu, hT⟩ := exists_component_subset_preimage_of_openMap
    f f.continuous f.isOpenMap C.val C.property y hc
  suffices h : P = Q ∨ P = T ∨ Q = T by
    rcases h with h | h | h
    · exact Or.inl (Subtype.ext (hP.symm.trans (h ▸ hQ)))
    · exact Or.inr (Or.inl (Subtype.ext (hP.symm.trans (h ▸ hT))))
    · exact Or.inr (Or.inr (Subtype.ext (hQ.symm.trans (h ▸ hT))))
  rcases both _ hp with a | a <;> rcases both _ hq with b | b
  · exact Or.inl (same_branch L hl hp hq hy hz a b)
  · rcases both _ ht with c | c
    · exact Or.inr (Or.inl (same_branch L hl hp ht hy hu a c))
    · exact Or.inr (Or.inr (same_branch R hr hq ht hz hu b c))
  · rcases both _ ht with c | c
    · exact Or.inr (Or.inr (same_branch L hl hq ht hz hu b c))
    · exact Or.inr (Or.inl (same_branch R hr hp ht hy hu a c))
  · exact Or.inl (same_branch R hr hp hq hy hz a b)

/-- No triple point is possible in an actual nodal fibre. -/
theorem no_triple [IsLocallyNoetherian X] (h : AtWorstNodal q) (x : X)
    (A B C : IrreducibleComponent X) (ha : x ∈ A.val) (hb : x ∈ B.val) (hc : x ∈ C.val) :
    A = B ∨ A = C ∨ B = C := by
  rcases h x with hs | hnode
  · have := actualSmoothAt_stalk_isDomain q x hs
    exact Or.inl (Subtype.ext (actual_uniqueComponent_of_integralStalk x _ _
      A.property B.property ha hb))
  obtain ⟨c⟩ := hnode
  let : Etale c.toCurve := c.curveEtale
  let : Etale c.toNode := c.nodeEtale
  obtain ⟨k, y, hy⟩ := c.U.affineCover.exists_eq c.point
  let U := c.U.affineCover.X k
  let t := c.U.affineCover.f k
  let f := t ≫ c.toCurve
  let g := t ≫ c.toNode
  let : Etale f := inferInstanceAs (Etale (t ≫ c.toCurve))
  let : Etale g := inferInstanceAs (Etale (t ≫ c.toNode))
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace ↥U := inferInstanceAs (CompactSpace ↥(c.U.affineCover.X k))
  let : AlgebraicGeometry.IsNoetherian U := ⟨⟩
  have hx : f y = x := by change c.toCurve (t y) = x; rw [hy, c.curve_point]
  exact chart_two f g y A B C (hx.symm ▸ ha) (hx.symm ▸ hb) (hx.symm ▸ hc)

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
