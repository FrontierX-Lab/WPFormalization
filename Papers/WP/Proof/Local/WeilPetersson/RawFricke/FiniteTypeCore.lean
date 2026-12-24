import Papers.WP.Proof.Local.BorderedSource.TotalFaces
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.StrongClassical
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry

/-! Interior and finite core area are forced by faithfulness and discreteness
for holonomy of an actual cofinite reference deck group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Stage1 WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- A faithful homomorphic image of a torsion-free actual reference deck has
the same torsion constraint on every element of its literal range. -/
theorem faithful_representation_range_torsionFree {R : CofiniteSurfaceGroup}
    (rho : Representation R) (hρ : Function.Injective rho.hom) :
    WP.V5.Local.TorsionFree rho.hom.range := by
  intro g n hn hPow
  obtain ⟨a, ha⟩ := g.property
  have haPow : a ^ n = 1 := hρ (by
    rw [map_pow, ha, map_one]
    exact congrArg Subtype.val hPow)
  exact Subtype.ext (ha.symm.trans (by simp [R.val.property.2 a n hn haPow]))

/-- The same physical convex core has nonempty interior and finite area even
when the ambient represented surface has infinite area. -/
theorem faithful_discrete_representation_core {R : CofiniteSurfaceGroup}
    (rho : Representation R) (hρ : Function.Injective rho.hom)
    (hD : DiscreteTopology rho.hom.range) :
    (interior (CoreCover.coreDomain rho.hom.range)).Nonempty ∧
      convexCoreArea (representationImage R rho hD
        (faithful_representation_range_torsionFree rho hρ)) ≠ ⊤ := by
  let G := representationImage R rho hD (faithful_representation_range_torsionFree rho hρ)
  let := hD
  let : IsCancelSMul rho.hom.range ℍ :=
    CoherentLift.native_free_of_torsionFree rho.hom.range G.property.2
  have hRefFg := WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    R.val R.property.2
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr hRefFg
  let : Group.FG rho.hom.range := Group.fg_of_surjective rho.hom.rangeRestrict_surjective
  have hFg : rho.hom.range.FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  have hNc : ¬IsCyclic rho.hom.range := by
    intro hCyc
    let := hCyc
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective rho.hom.rangeRestrict (fun _ _ h => hρ (congrArg Subtype.val h)))
  let l := CoherentLift.surfaceLift G
  let : DiscreteTopology l.group := CoherentLift.lift_discrete rho.hom.range l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free rho.hom.range l
  obtain ⟨hI, _, hArea, _⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry rho.hom.range l hFg hNc
  refine ⟨hI, ?_⟩
  let K := CoreCover.coreDomain rho.hom.range
  let E := liftHomeomorph G l
  let S := imageDomain l.group K
  have hS : IsClosed S :=
    imageDomain_closed l.group K (FGCore.core_invariant rho.hom.range l)
      (CoreCover.coreDomain_closed rho.hom.range)
  have hImage : E '' S = convexCoreRegion G := by
    rw [show S = WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' K from rfl,
      image_image]
    rfl
  have hTarget : MeasurableSet (convexCoreRegion G) :=
    (hImage ▸ E.isClosedMap S hS).measurableSet
  have hPre : E ⁻¹' convexCoreRegion G = S := by
    rw [← hImage, E.injective.preimage_image]
  have hAreaEq := (NativeQuotient.liftForward_measurePreserving G l).measure_preimage
    hTarget.nullMeasurableSet
  change WP.Geometry.HyperbolicModel.OrbitSurface.area l.group (E ⁻¹' convexCoreRegion G) =
    area G (convexCoreRegion G) at hAreaEq
  rw [hPre] at hAreaEq
  exact hAreaEq.symm.trans_ne hArea

#print axioms faithful_representation_range_torsionFree
#print axioms faithful_discrete_representation_core

end WP.V5.Local.BorderedSource
