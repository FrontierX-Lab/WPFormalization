import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Packing

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicULift
open Set MeasureTheory
open WP.External.HyperbolicPacking

/-- The EXISTING actual double, with both point and primitive labels lifted.
Inclusions, actual physical areas and every local packing field are proved
to agree; no doubling or packing conclusion is introduced as a new premise. -/
def liftDouble {B : BorderedGeometry.{0, 0}} (D : DoublingClassics B) :
    DoublingClassics (liftBordered.{u, v} B) where
  complete := liftSurface D.complete
  curves := liftCurves D.curves
  packing := liftPacking D.packing
  includePoint p := ULift.up (D.includePoint p.down)
  point_injective x y he := by
    apply ULift.ext
    exact D.point_injective (ULift.up_injective he)
  local_isometry p := by
    obtain ⟨r, hr, hi⟩ := D.local_isometry p.down
    refine ⟨r, hr, ?_⟩
    intro x hx y hy
    exact hi x.down hx y.down hy
  includePrimitive γ := ULift.up (D.includePrimitive γ.down)
  primitive_injective x y he := by
    apply ULift.ext
    exact D.primitive_injective (ULift.up_injective he)
  length_preserved γ := D.length_preserved γ.down
  trace_preserved γ := by
    rcases γ with ⟨γ⟩
    change (liftCurves D.curves).trace (ULift.up (D.includePrimitive γ)) =
      (fun p : ULift.{u} B.surface.Point => ULift.up (D.includePoint p.down)) ''
        (liftCurves B.curves).trace (ULift.up γ)
    rw [liftCurves_trace, liftCurves_trace, D.trace_preserved,
      Set.image_image, Set.image_image]
  area_double := by
    change liftArea.{u} D.complete.area univ ≤ 2 * liftArea.{u} B.surface.area univ
    rw [liftArea_univ, liftArea_univ]
    exact D.area_double

theorem liftDouble_includePoint {B : BorderedGeometry.{0, 0}} (D : DoublingClassics B)
    (p : B.surface.Point) :
    (liftDouble.{u, v} D).includePoint (ULift.up p) = ULift.up (D.includePoint p) := rfl

theorem liftDouble_includePrimitive {B : BorderedGeometry.{0, 0}} (D : DoublingClassics B)
    (γ : B.curves.Primitive) :
    (liftDouble.{u, v} D).includePrimitive (ULift.up γ) = ULift.up (D.includePrimitive γ) := rfl

end WP.V5.Stage1.IntrinsicULift
