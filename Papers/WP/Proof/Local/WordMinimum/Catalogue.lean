import Papers.WP.Proof.Local.WordMinimum.Axis
import Papers.WP.Proof.Geometry.ActualFiniteGeodesicCutLifts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordMinimum
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Stage1

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) (W : Finset PSL2)
  (D : WordRootFamily Gamma W)

/-- The actual primitive native class of an actual axial word's root. -/
def wordClass (w : axialWords W) : Classes.Primitive l.group :=
  Classes.classOf l.group (nativePrimitiveAxis Gamma l (D w).root)

/-- Actual finite native primitive classes, with duplicates only deduplicated
by the existing unoriented primitive conjugacy quotient. -/
def wordCatalogue : Finset (Classes.Primitive l.group) :=
  Finset.univ.image (wordClass Gamma l W D)

/-- Exact physical projected word trace, independent of any root period or
primitive representative choice. -/
theorem wordClass_trace (w : axialWords W) :
    Classes.trace l.group (wordClass Gamma l W D w) =
      OrbitSurface.projection l.group '' axisSet w.val := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  rw [wordClass,Classes.trace_classOf]
  change OrbitSurface.projection l.group '' range (D w).root.axis = _
  rw [(D w).axisSet_eq]

theorem wordCatalogue_cutTrace :
    cutTrace l.group (wordCatalogue Gamma l W D) =
      ⋃ w : axialWords W, OrbitSurface.projection l.group '' axisSet w.val := by
  ext p
  constructor
  · rintro ⟨c,hc,hp⟩
    obtain ⟨w,_hw,rfl⟩ := Finset.mem_image.mp hc
    exact mem_iUnion.mpr ⟨w,(wordClass_trace Gamma l W D w) ▸ hp⟩
  · intro hp
    obtain ⟨w,hw⟩ := mem_iUnion.mp hp
    exact ⟨wordClass Gamma l W D w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,
      (wordClass_trace Gamma l W D w).symm ▸ hw⟩

end WP.V5.Local.WordMinimum
