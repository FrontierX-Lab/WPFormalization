import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedSmoothMark

/-! Smoothness of all surviving sections on the detached component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach


variable {S X Y Z : Scheme.{0}} {p : X ⟶ S} {r : Z ⟶ S} {b : S ⟶ X}
    {c : S ⟶ Z} {i : X ⟶ Z} {j : Y ⟶ Z} [IsClosedImmersion i] [IsClosedImmersion j]

def restrict [IsReduced Z] (hi : i ≫ r = p) (hc : Set.range i ∪ Set.range j = Set.univ)
    (he : b ≫ i = c) (hd : Disjoint (Set.range c) (Set.range j))
    (M : SmoothSectionNeighbourhood r c) : SmoothSectionNeighbourhood p b := by
  let W : Z.Opens := ⟨(Set.range j)ᶜ,j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let u := pullback.fst i W.ι
  let v := pullback.snd i W.ι
  let _ : Surjective v := by
    constructor
    intro z
    have hz : z.val ∈ Set.range i ∪ Set.range j := hc.symm ▸ Set.mem_univ _
    obtain ⟨t,ht⟩ := hz.resolve_right z.property
    obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback (.of_hasPullback i W.ι) t z ht
    exact ⟨w,hw⟩
  let _ : IsIso v := isIso_of_isClosedImmersion_of_surjective v
  let _ : IsOpenImmersion (u ≫ i) :=
    (show u ≫ i = v ≫ W.ι from pullback.condition).symm ▸
      inferInstanceAs (IsOpenImmersion (v ≫ W.ι))
  have hcW : Set.range c ⊆ Set.range W.ι := by
    intro x hx
    exact ⟨⟨x, Set.disjoint_left.mp hd hx⟩,rfl⟩
  let d := IsOpenImmersion.lift W.ι c hcW
  have h : b ≫ i = d ≫ W.ι := he.trans (IsOpenImmersion.lift_fac _ _ _).symm
  let l := pullback.lift b d h
  have hl : l ≫ u = b := pullback.lift_fst _ _ _
  let _ : IsOpenImmersion M.j := M.open_j
  let _ : Smooth (M.j ≫ r) := M.smooth
  let f := pullback.fst (u ≫ i) M.j
  let g := pullback.snd (u ≫ i) M.j
  have hg : l ≫ u ≫ i = M.sectionLift ≫ M.j := by rw [← Category.assoc,hl,he,M.factor]
  refine {
    U := _
    j := f ≫ u
    sectionLift := pullback.lift l M.sectionLift hg
    factor := (pullback.lift_fst_assoc _ _ _ _).trans hl
    smooth := ?_ }
  have eq : (f ≫ u) ≫ p = g ≫ M.j ≫ r := by
    rw [← hi,Category.assoc,← Category.assoc u,← Category.assoc,
      show f ≫ u ≫ i = g ≫ M.j from pullback.condition,Category.assoc]
  rw [eq]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
