import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Double

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.IntrinsicULift
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

theorem liftInterior (B : BorderedGeometry.{0, 0}) :
    intrinsicInterior (liftBordered.{u, v} B) = ULift.up '' intrinsicInterior B := by
  change (ULift.up ∘ B.surface.project) '' interior B.surface.domain = _
  exact Set.image_comp _ _ _

theorem liftBoundarySet (B : BorderedGeometry.{0, 0}) :
    intrinsicBoundary (liftBordered.{u, v} B) = ULift.up '' intrinsicBoundary B := by
  change (ULift.up ∘ B.surface.project) '' frontier B.surface.domain = _
  exact Set.image_comp _ _ _

theorem mem_liftInterior (B : BorderedGeometry.{0, 0}) (p : B.surface.Point) :
    ULift.up p ∈ intrinsicInterior (liftBordered.{u, v} B) ↔ p ∈ intrinsicInterior B := by
  rw [liftInterior]
  simp only [Set.mem_image, ULift.up_inj, exists_eq_right]

theorem image_down_up {X : Type} {Y : Type*} (f : X → Y) (s : Set X) :
    (fun p : ULift.{u} X => f p.down) '' (ULift.up '' s) = f '' s := by
  rw [Set.image_image]

theorem liftedPoint_image (B : BorderedGeometry.{0, 0}) {Y : Type*}
    (f : B.surface.Point → Y) :
    (fun p : ULift.{u} B.surface.Point => f p.down) ''
      intrinsicInterior (liftBordered.{u, v} B) = f '' intrinsicInterior B := by
  rw [liftInterior, image_down_up]

/-- The SAME formal boundary index set; each primitive label is only lifted.
No two sides are merged and no new boundary catalogue is chosen. -/
def liftBoundary {B : BorderedGeometry.{0, 0}} (R : BoundaryRealization B) :
    BoundaryRealization (liftBordered.{u, v} B) where
  curve j := ULift.up (R.curve j)
  injective i j he := R.injective (ULift.up_injective he)
  simple j := by
    intro s hs t ht he
    apply R.simple j hs ht
    exact ULift.up_injective he
  disjoint i j hij := by
    change Disjoint ((liftCurves B.curves).trace (ULift.up (R.curve i)))
      ((liftCurves B.curves).trace (ULift.up (R.curve j)))
    rw [liftCurves_trace, liftCurves_trace]
    exact Set.disjoint_image_of_injective ULift.up_injective (R.disjoint i j hij)
  cover := by
    change (⋃ j, (liftCurves B.curves).trace (ULift.up (R.curve j))) =
      intrinsicBoundary (liftBordered B)
    simp only [liftCurves_trace]
    rw [← Set.image_iUnion, R.cover, liftBoundarySet]

theorem liftBoundary_label {B : BorderedGeometry.{0, 0}} (R : BoundaryRealization B)
    (j : Fin B.boundaries) :
    (liftBoundary.{u, v} R).curve j = ULift.up (R.curve j) := rfl

theorem liftBoundary_length {B : BorderedGeometry.{0, 0}} (R : BoundaryRealization B) :
    boundaryLength (liftBoundary.{u, v} R) = boundaryLength R := rfl

end WP.V5.Stage1.IntrinsicULift
