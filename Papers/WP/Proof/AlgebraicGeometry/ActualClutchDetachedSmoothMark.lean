import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedFamilyFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre

/-! Restoring the attaching section as a smooth marked point. -/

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

private theorem mem_locus_of_smoothAt_residue {X R : Scheme.{0}} (f : X ⟶ R)
    [Flat f] [LocallyOfFinitePresentation f] (s : R) (y : f.fiber s)
    (hy : SmoothAt (f.fiberToSpecResidueField s) y) : f.fiberι s y ∈ f.smoothLocus := by
  let x := f.fiberι s y
  have hx : f x = s := by
    change (f.fiberι s ≫ f) y = _
    rw [Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hs : ((f.fiberToSpecResidueField s).stalkMap y).hom.FormallySmooth := by
    let b := f.fiberToSpecResidueField s
    let : LocallyOfFinitePresentation b :=
      MorphismProperty.pullback_snd f (R.fromSpecResidueField s) inferInstance
    change y ∈ b.smoothLocus
    obtain ⟨U, j, hj, z, hz, hu⟩ := hy
    let : IsOpenImmersion j := hj
    let : Smooth (j ≫ b) := SmoothOfRelativeDimension.smooth 1 (j ≫ b)
    rw [← hz]
    change z ∈ j ⁻¹ᵁ b.smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  have move (z : X) (e : f.fiberι s y = z) : z ∈ f.smoothLocus := by
    have hz : f z = s := by rw [← e]; exact hx
    clear hx
    clear x
    subst s
    have he : y = f.asFiber z := (f.fiberι (f z)).isEmbedding.injective
      (e.trans (f.fiberι_asFiber z).symm)
    rw [he] at hs
    exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus f z hs
  exact move _ rfl

def neighbourhood {S X : Scheme.{0}} {p : X ⟶ S} {a : S ⟶ X}
    [Flat p] [LocallyOfFinitePresentation p] (ha : a ≫ p = 𝟙 _)
    (hs : ∀ (K : Type) [Field K] (y : pt K ⟶ S),
      SmoothAt (pullback.snd p y) (sec y ha (IsLocalRing.closedPoint K))) :
    SmoothSectionNeighbourhood p a := by
  have hr : Set.range a ⊆ Set.range p.smoothLocus.ι := by
    rintro _ ⟨x,rfl⟩
    let y := S.fromSpecResidueField x
    let z := IsLocalRing.closedPoint (S.residueField x)
    have he : p.fiberι x (sec y ha z) = a x := by
      change (sec y ha ≫ pullback.fst p y) z = _
      rw [sec_fst,Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have hx := mem_locus_of_smoothAt_residue p x _ (hs _ y)
    change p.fiberι x (sec y ha z) ∈ p.smoothLocus at hx
    rw [he] at hx
    exact ⟨⟨_,hx⟩,rfl⟩
  refine {
    U := _
    j := p.smoothLocus.ι
    sectionLift := IsOpenImmersion.lift _ _ hr
    factor := IsOpenImmersion.lift_fac _ _ _
    smooth := ?_ }
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  ext z
  exact ⟨fun _ => trivial, fun _ => z.property⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
