import Papers.WP.Proof.AlgebraicGeometry.ActualClutchNodal

/-! A remaining marked section keeps a smooth neighbourhood over the full base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {S X Y Z : Scheme.{0}} {a d : S ⟶ X} {b : S ⟶ Y}
    {i : X ⟶ Z} {j : Y ⟶ Z}

theorem disjoint_other (h : IsPullback a b i j)
    (hd : Disjoint (Set.range d) (Set.range a)) :
    Disjoint (Set.range (d ≫ i)) (Set.range j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨t, ht, _⟩ := Scheme.exists_preimage_of_isPullback h (d x) y hy.symm
  exact Set.disjoint_left.mp hd (Set.mem_range_self x) ⟨t, ht⟩

/-- Smoothness neighbourhood for a section avoiding the attaching section.
Interchanging the two branches gives the statement for the other side. -/
def smooth [IsReduced Z] [IsClosedImmersion i] [IsClosedImmersion j]
    (p : X ⟶ S) (r : Z ⟶ S) (hi : i ≫ r = p) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hd : Disjoint (Set.range d) (Set.range a)) (sd : SmoothSectionNeighbourhood p d) :
    SmoothSectionNeighbourhood r (d ≫ i) := by
  let U : Z.Opens := ⟨(Set.range j)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let f := pullback.fst i U.ι
  let g := pullback.snd i U.ι
  have he : f ≫ i = g ≫ U.ι := pullback.condition
  have : Surjective g := by
    constructor
    intro z
    have hz : z.val ∈ Set.range i ∪ Set.range j := by rw [hc]; trivial
    obtain ⟨w, hw⟩ := hz.resolve_right z.property
    obtain ⟨t, _, ht⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback i U.ι) w z hw
    exact ⟨t, ht⟩
  have : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  have hd' : Set.range (d ≫ i) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.disjoint_left.mp (disjoint_other h hd)
  let u := IsOpenImmersion.lift U.ι (d ≫ i) hd'
  have hu : u ≫ U.ι = d ≫ i := IsOpenImmersion.lift_fac _ _ _
  let t := pullback.lift d u hu.symm
  have ht : t ≫ f = d := pullback.lift_fst _ _ _
  let x := pullback.fst sd.j f
  let y := pullback.snd sd.j f
  have : IsOpenImmersion sd.j := sd.open_j
  have : Smooth (sd.j ≫ p) := sd.smooth
  let v := pullback.lift sd.sectionLift t (sd.factor.trans ht.symm)
  have hv : v ≫ x = sd.sectionLift := pullback.lift_fst _ _ _
  have hcomp : y ≫ g ≫ U.ι = x ≫ sd.j ≫ i := by
    rw [← he, ← Category.assoc, ← show x ≫ sd.j = y ≫ f from pullback.condition,
      Category.assoc]
  refine { U := _, j := y ≫ g ≫ U.ι, sectionLift := v, factor := ?_, smooth := ?_ }
  · rw [hcomp, ← Category.assoc, hv, ← Category.assoc, sd.factor]
  rw [hcomp, Category.assoc, Category.assoc, hi]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.Clutch
