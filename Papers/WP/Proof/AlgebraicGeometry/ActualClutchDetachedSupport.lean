import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedBranch

/-! A nontrivial irreducible tail meets its exact closed complement at the attaching point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} [IsNoetherian Z]
    [PreconnectedSpace ↥Z] [IrreducibleSpace ↥Y] [Nontrivial ↥Y]
    {a : pt K ⟶ X} {b : pt K ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [IsClosedImmersion i] [IsClosedImmersion j]

theorem complement (hp : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (hn : ¬ Surjective j) :
    Set.range j ∈ irreducibleComponents Z ∧ Set.range i = otherComponentSet (Set.range j) := by
  let A := Set.range i
  let T := Set.range j
  let o := IsLocalRing.closedPoint K
  have hA : IsClosed A := i.isClosedEmbedding.isClosed_range
  have hT : IsClosed T := j.isClosedEmbedding.isClosed_range
  have hx {x : Z} (h₁ : x ∈ A) (h₂ : x ∈ T) : x = j (b o) := by
    obtain ⟨u,rfl⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback hp u v hv.symm
    rw [← hv,← hw,Subsingleton.elim w o]
  have hnot : ¬ T ⊆ A := by
    obtain ⟨v,hv⟩ := exists_ne (b o)
    intro h
    exact hv (j.isClosedEmbedding.injective
      (hx (h (Set.mem_range_self v)) (Set.mem_range_self v)))
  have alt {C : Set Z} (hC : IsIrreducible C) : C ⊆ A ∨ C ⊆ T :=
    isPreirreducible_iff_isClosed_union_isClosed.mp hC.2 A T hA hT
      (hc.symm ▸ Set.subset_univ _)
  have ht : T ∈ irreducibleComponents Z := by
    have he := (IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn
    rw [Set.image_univ] at he
    exact ⟨he, fun _ h' hs => (alt h').resolve_left (fun h => hnot (hs.trans h))⟩
  let R := otherComponentSet T
  have hR : IsClosed R := (otherComponentsClosed T).isClosed
  have hRT : R ⊆ A := by
    rintro x ⟨C,hC,hne,hx'⟩
    exact ((alt hC.1).resolve_right (fun h => hne (h.antisymm (hC.2 ht.1 h)))) hx'
  have hcover : Set.univ ⊆ T ∪ R := by
    intro x _
    by_cases he : irreducibleComponent x = T
    · exact Or.inl (he ▸ mem_irreducibleComponent)
    exact Or.inr ⟨_,irreducibleComponent_mem_irreducibleComponents x,he,mem_irreducibleComponent⟩
  have hm : (T ∩ R).Nonempty := by
    by_contra hh
    have e := isPreconnected_iff_subset_of_disjoint_closed.mp
      (PreconnectedSpace.isPreconnected_univ (α := ↥Z)) T R hT hR hcover
      (Set.eq_empty_of_forall_notMem fun x h => hh ⟨x,h.2⟩)
    exact hn ⟨Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset
      (e.resolve_right fun h => hnot ((Set.subset_univ _).trans (h.trans hRT))))⟩
  obtain ⟨z,hz,hz'⟩ := hm
  refine ⟨ht,Set.Subset.antisymm ?_ hRT⟩
  intro x hu
  rcases hcover (Set.mem_univ x) with hw|hw
  · exact ((hx (hRT hz') hz).trans (hx hu hw).symm) ▸ hz'
  exact hw

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
