import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Factory
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea

/-! Area transport for the canonical native closed root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set MeasureTheory _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups

universe u v

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (F : Finset B.curves.Primitive)
  (hs : ∀ γ ∈ F, Set.InjOn (B.surface.project ∘ (B.curves.representative γ).axis)
    (Ico 0 (B.curves.length γ)))
  (hd : ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → Disjoint (B.curves.trace γ) (B.curves.trace δ))
  (z : ℍ) (hz : z ∈ cutOpen l.group
    (WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F))

local notation "FSL" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F

/-- The native source piece carries the pullback of original-surface area
restricted to its actual open image. This transports areas of individual
side sets, including in a closed pruning root. -/
theorem native_source_cut_point_measurePreserving :
    let Q := sourceFiniteCutPiece B hc l F hs hd z hz
    MeasurePreserving Q.point Q.model.surface.area
      (B.surface.area.restrict (Q.point '' intrinsicInterior Q.model)) := by
  let Q := sourceFiniteCutPiece B hc l F hs hd z hz
  let E := sourceIsometry B.surface hc l
  let μ := ConvexDomain.canonicalArea (pieceGroup l.group FSL z) (pieceDomain l.group FSL z)
  let Ω := ambientComponentImage l.group FSL z
  have hΩ : Q.point '' intrinsicInterior Q.model = E '' Ω := by
    dsimp only [Q, sourceFiniteCutPiece]
    rw [sourcePiece_image]
    let HF := source_lift_finite_area B.surface hc l
    let HS := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l F hs
    let HD := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l F hd
    change E '' (closedPieceAmbientMap l.group FSL z ''
      intrinsicInterior (OriginalBD.borderedGeometry l.group FSL z hz HF HS HD)) = E '' Ω
    rw [IntrinsicBoundary.ambient_image_interior]
  have hEm : MeasurableSet (E '' Ω) :=
    E.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (ambientComponentImage_open l.group FSL z).measurableSet
  have hE := (sourceIsometry_area B.surface hc l).restrict_preimage hEm
  rw [Set.preimage_image_eq _ E.injective] at hE
  have hcut := WP.V5.Stage1.FermiCollar.actual_closed_cut_measurePreserving l.group FSL z hz
  have hdown : MeasurePreserving ULift.down Q.model.surface.area μ := by
    refine ⟨measurable_down, ?_⟩
    change Measure.map ULift.down (Measure.map ULift.up μ) = μ
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  change MeasurePreserving Q.point Q.model.surface.area
    (B.surface.area.restrict (Q.point '' intrinsicInterior Q.model))
  rw [hΩ]
  change MeasurePreserving (E ∘ closedPieceAmbientMap l.group FSL z ∘ ULift.down)
    Q.model.surface.area (B.surface.area.restrict (E '' Ω))
  exact hE.comp (hcut.comp hdown)

/-- A native intrinsic side retains at least its full area when
viewed in the original surface. -/
theorem native_source_cut_area_le_image
    (hEmb : IsClosedEmbedding (sourceFiniteCutPiece B hc l F hs hd z hz).point)
    (s : Set (sourceFiniteCutPiece B hc l F hs hd z hz).model.surface.Point) :
    let Q := sourceFiniteCutPiece B hc l F hs hd z hz
    Q.model.surface.area s ≤ B.surface.area (Q.point '' s) := by
  let Q := sourceFiniteCutPiece B hc l F hs hd z hz
  have hm := native_source_cut_point_measurePreserving B hc l F hs hd z hz
  change MeasurePreserving Q.point Q.model.surface.area
    (B.surface.area.restrict (Q.point '' intrinsicInterior Q.model)) at hm
  calc
    Q.model.surface.area s = (B.surface.area.restrict (Q.point '' intrinsicInterior Q.model))
        (Q.point '' s) := by
      rw [← hm.map_eq, hEmb.measurableEmbedding.map_apply,
        Set.preimage_image_eq _ hEmb.injective]
    _ ≤ B.surface.area (Q.point '' s) := Measure.restrict_le_self _

end WP.V5.EndpointCuts
