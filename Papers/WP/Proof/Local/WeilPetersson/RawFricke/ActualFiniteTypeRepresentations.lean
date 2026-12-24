import Papers.WP.Proof.Local.WeilPetersson.RawFricke.FiniteTypeCore
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.ConvexCoreTruncation
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue
import Papers.WP.Proof.Local.MarkedReference.ActualTargetOpenCore
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType

/-! Every faithful discrete representation of the original reference
group has a complete finite-type quotient. Its actual finitely generated
convex-core double supplies the literal finite cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1 WP.V5.Stage1.CoreDoubleSeam WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.CompleteFiniteType
local notation "SLOrbitSurface" => WP.Geometry.HyperbolicModel.OrbitSurface
open WP.Topology WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD

variable (R : CofiniteSurfaceGroup)

/-- Faithful, discrete actual homomorphisms in the original evaluation space. -/
def faithfulDiscreteLocus : Set (Representation R) :=
  {rho | Function.Injective rho.hom ∧ DiscreteTopology rho.hom.range}

abbrev FaithfulDiscreteRepresentation := faithfulDiscreteLocus R

theorem measurableSet_faithfulDiscreteLocus : MeasurableSet (faithfulDiscreteLocus R) :=
  (measurableSet_faithful_representation R).inter (measurableSet_discrete_representation_image R)

/-- The literal represented quotient group at a faithful discrete point. -/
def representedSurface (rho : FaithfulDiscreteRepresentation R) : SurfaceGroup :=
  representationImage R rho.val rho.property.2
    (faithful_representation_range_torsionFree rho.val rho.property.1)

def representedDeckEquiv (rho : FaithfulDiscreteRepresentation R) :
    Deck R.val ≃* Deck (representedSurface R rho) :=
  MulEquiv.ofBijective rho.val.hom.rangeRestrict
    ⟨fun _ _ h => rho.property.1 (congrArg Subtype.val h),rho.val.hom.rangeRestrict_surjective⟩

/-- The actual complete represented quotient belongs to the countable family
of genuine finite-type models. This includes the closed and infinite-area
cases, using the finite area of the physical convex core. -/
theorem exists_actual_finite_type_representation (rho : FaithfulDiscreteRepresentation R) :
    ∃ g b : ℕ, Nonempty (OrbitSurface (representedSurface R rho) ≃ₜ finiteTypeModel g b) := by
  let G := representedSurface R rho
  let l := CoherentLift.surfaceLift G
  let : DiscreteTopology rho.val.hom.range := rho.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l
  let : IsCancelSMul (Deck G) ℍ :=
    CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck G) l
  have hFGref := WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    R.val R.property.2
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr hFGref
  let : Group.FG (Deck G) := Group.fg_of_surjective (representedDeckEquiv R rho).surjective
  have hFG : (Deck G).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  have hNC : ¬IsCyclic (Deck G) := by
    intro hC
    let := hC
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective (representedDeckEquiv R rho).toMonoidHom (representedDeckEquiv R rho).injective)
  let C := CoreCover.coreDomain (Deck G)
  have hInv : Invariant l.group C := FGCore.core_invariant (Deck G) l
  have hc : IsClosed C := CoreCover.coreDomain_closed (Deck G)
  obtain ⟨hInt,hGeo,hArea,hFrontier⟩ := StrongFGCore.Classical.finitelyGenerated_core_geometry
    (Deck G) l hFG hNC
  have hConv : GeodesicallyConvex C := CoreCover.coreDomain_convex (Deck G)
  have hB := CompactCoreBoundary.boundary_compact_of_projected_frontier l.group C hInv hc hFrontier
  obtain ⟨o,ho⟩ := hInt
  let Δ := wallEvenSL l.group C o ho
  let : DiscreteTopology Δ := wallEvenSL_discrete l.group C hInv hc hConv hGeo o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free l.group C hInv hc hConv hGeo o ho
  let F := seamClasses l.group C hInv hc hConv hGeo o ho hB
  let hD := pieceGroup_eq l.group C hInv hc hConv hGeo o ho hB
  have hz : o ∈ cutOpen Δ F := interior_subset_cutOpen l.group C hInv hc hConv hGeo o ho hB ho
  have hf := CoreCatalogue.even_finite_area l.group C hInv hc hConv hGeo o ho hArea
  have hs := seamClasses_simple l.group C hInv hc hConv hGeo o ho hB
  have hd := seamClasses_disjoint l.group C hInv hc hConv hGeo o ho hB
  let K := borderedGeometry Δ F o hz hf hs hd
  obtain ⟨B,m,Q,hFree,_,_,_⟩ := borderedGeometry_genus_semantics Δ F o hz hf hs hd
  obtain ⟨e⟩ := actual_target_quotient_openCore Δ F hs hd o hz hf
  have hType : Nonempty (SLOrbitSurface (pieceGroup Δ F o) ≃ₜ finiteTypeModel K.genus m) := by
    refine ⟨e.trans (Q.homeomorph.subtype fun x => ?_)⟩
    rw [← hFree]
    exact not_congr (Q.mem_boundary_iff x)
  rw [hD] at hType
  obtain ⟨H⟩ := hType
  exact ⟨K.genus,m,⟨(liftHomeomorph G l).symm.trans H⟩⟩

end WP.V5.Local.BorderedSource
