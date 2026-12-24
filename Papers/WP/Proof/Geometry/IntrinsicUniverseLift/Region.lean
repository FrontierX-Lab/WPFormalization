import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Piece

noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicULift
open Set MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "SLB" => CompleteFiniteType.completeBorderedGeometry l.group
  (WP.V5.Stage1.CoherentLift.source_lift_finite_area B.surface hc l)
local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l
local notation "e" => WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l

/-- The existing actual region's frontier and PHYSICAL area semantics are
transported to the SAME original source; no scalar-only area match is assumed. -/
theorem sourcePiece_region (P : IntrinsicPiece SLB) (R : IntrinsicRegionData SLB P) :
    IntrinsicRegionData B (sourcePiece B hc l P) := by
  constructor
  · rw [sourcePiece_image]
    change frontier ((E) '' (P.point '' intrinsicInterior P.model)) =
      ⋃ j, B.curves.trace ((e).symm (P.primitiveProjection (P.boundary.curve j)))
    let U : Set (OrbitSurface l.group) := P.point '' intrinsicInterior P.model
    have hfront : frontier ((E) '' U) = (E) '' frontier U :=
      ((E).toHomeomorph.image_frontier U).symm
    change frontier ((E) '' U) = _
    calc
      _ = (E) '' frontier U := hfront
      _ = (E) '' (⋃ j, Classes.trace l.group (P.primitiveProjection (P.boundary.curve j))) :=
        congrArg (fun K : Set (OrbitSurface l.group) => (E) '' K) R.frontier_image
      _ = _ := by
        rw [Set.image_iUnion]
        congr 1
        funext j
        exact IntrinsicTransport.primitiveEquiv_inverse_trace B.surface hc B.curves l _
  · rw [sourcePiece_image]
    change B.surface.area ((E) '' (P.point '' intrinsicInterior P.model)) =
      (liftSurface.{u} P.model.surface).area univ
    rw [liftSurface_area_univ]
    let U : Set (OrbitSurface l.group) := P.point '' intrinsicInterior P.model
    have hopen : IsOpen ((E) '' U) := (E).toHomeomorph.isOpenMap _ P.image_open
    have hm := (WP.V5.Stage1.CoherentLift.sourceIsometry_area B.surface hc l).measure_preimage
      (s := (E) '' U) hopen.measurableSet.nullMeasurableSet
    rw [Set.preimage_image_eq U (E).injective] at hm
    exact hm.symm.trans R.area_image

/-- Distinct projected physical boundary classes remain disjoint. Formal
boundary indices themselves are retained; no projection-injectivity field
is inserted when two different sides project to the same ambient curve. -/
theorem sourcePiece_boundaryData (P : IntrinsicPiece SLB) (D : IntrinsicBoundaryData SLB P) :
    IntrinsicBoundaryData B (sourcePiece B hc l P) := by
  constructor
  intro i j hij
  have hne : P.primitiveProjection (P.boundary.curve i) ≠
      P.primitiveProjection (P.boundary.curve j) := by
    intro he
    exact hij (congrArg (e).symm he)
  have hd := D.disjoint i j hne
  have h := WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_disjoint_iff B.surface hc B.curves l
    ((e).symm (P.primitiveProjection (P.boundary.curve i)))
    ((e).symm (P.primitiveProjection (P.boundary.curve j)))
  simp only [Equiv.apply_symm_apply] at h
  exact h.mp hd

theorem sourcePiece_boundaryLength (P : IntrinsicPiece SLB) :
    boundaryLength (sourcePiece B hc l P).boundary = boundaryLength P.boundary := rfl

theorem sourcePiece_double (P : IntrinsicPiece SLB) :
    (sourcePiece B hc l P).double = liftDouble.{u, v} P.double := rfl

/-- Both semantic companions refer to the SAME transported piece. -/
theorem sourcePiece_companions (P : IntrinsicPiece SLB) (R : IntrinsicRegionData SLB P)
    (D : IntrinsicBoundaryData SLB P) :
    IntrinsicRegionData B (sourcePiece B hc l P) ∧
      IntrinsicBoundaryData B (sourcePiece B hc l P) :=
  ⟨sourcePiece_region B hc l P R, sourcePiece_boundaryData B hc l P D⟩

end WP.V5.Stage1.IntrinsicULift
