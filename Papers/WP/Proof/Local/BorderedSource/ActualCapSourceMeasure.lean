import Papers.WP.Proof.Local.BorderedSource.ActualCoarseCapMask
import Papers.WP.Proof.Local.PreassignedCut.NativeImages
import Papers.WP.Proof.Geometry.CoherentSL.Area

/-! The actual cap's common-core coordinates transport its measure to the
actual open component of the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

universe u v w

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance actualCapSourceDisc : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance actualCapSourceFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- Through the common actual core and the original source isometry, the
literal closed cap carries area restricted to its open original piece. -/
theorem actual_same_marked_core_cap_original_measurePreserving
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) {Γ : SurfaceGroup} {Q : QuotientSurface.{w}}
    (Ccut : CoreCoordinateRealization
      (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz) Γ)
    (Ccap : CoreCoordinateRealization Q Γ) :
    let φ := sourceIsometry B.surface hc l
    let capPoint := φ ∘ closedPieceAmbientMap l.group F z ∘ (Ccut.point ∘ Ccap.point.symm)
    MeasurePreserving capPoint Q.area (B.surface.area.restrict (sourceImage B hc l F z)) := by
  let φ := sourceIsometry B.surface hc l
  let Ω := ambientComponentImage l.group F z
  have hΩ : MeasurableSet (φ '' Ω) :=
    φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (ambientComponentImage_open l.group F z).measurableSet
  have hφ := (sourceIsometry_area B.surface hc l).restrict_preimage hΩ
  rw [Set.preimage_image_eq _ φ.injective] at hφ
  exact hφ.comp (actual_same_marked_core_cap_ambient_measurePreserving l.group
    (source_lift_finite_area B.surface hc l) F hs hd z hz Ccut Ccap)

end WP.V5.Local.BorderedSource
