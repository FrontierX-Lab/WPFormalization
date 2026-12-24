import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.NativeGenusCusps
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Boundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.NativePantsEnds
open Set WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Stage1.IntrinsicULift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Remove only the formal universe lift of the WHOLE closed model. Its
actual physical boundary, including every point, is retained. -/
theorem unlift_hasPantsTopology (B : BorderedGeometry.{0,0})
    (hp : HasPantsTopology (liftBordered.{u,v} B)) : HasPantsTopology B := by
  obtain ⟨e,he⟩ := hp
  let up : B.surface.Point ≃ₜ (liftBordered.{u,v} B).surface.Point :=
    (pointEquiv.{u} B.surface.Point).symm.toHomeomorph
  refine ⟨up.trans e,?_⟩
  intro p
  have hb : p∈intrinsicBoundary B ↔ ULift.up p∈intrinsicBoundary (liftBordered.{u,v} B) := by
    rw [liftBoundarySet]
    simp only [mem_image,ULift.up_inj,exists_eq_right]
  exact hb.trans (he (ULift.up p))

/-- Direct consumer for Short's WHOLE native ULift completion topology.
Real native cusp classes, not old numeric cusp tags, occur in the output. -/
theorem native_zero_two_of_lifted_pants
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hp : HasPantsTopology (liftBordered.{u,v} (OriginalBD.borderedGeometry Delta F z hz hf hs hd)))
    (hb : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries=1)
    (hArea : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).surface.area univ=
      ENNReal.ofReal (2*Real.pi)) :
    OriginalBD.geometricGenus Delta F z hz hf hs hd=0 ∧
      Nat.card (ParabolicCuspClass (pieceGroup Delta F z))=2 :=
  native_genus_zero_two_cusps Delta F z hz hf hs hd (unlift_hasPantsTopology _ hp) hb hArea

end WP.V5.Stage1.NativePantsEnds
