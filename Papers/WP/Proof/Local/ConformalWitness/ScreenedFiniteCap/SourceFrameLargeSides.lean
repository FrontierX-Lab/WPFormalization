import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.LocalTwoSideEvent
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameWaist
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameSideArea

/-! Read both large local area certificates on the same original source
waist, as whole physical side areas in the original WP quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.TupleIntegral WP.V5.Local.Statements WP.V5.Local.FrameRight
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.V5.Stage1

/-- A sampled frame with the original two-large-sides event has an actual
simple source waist of the same length, in the root tube, and both upper
half-plane side witnesses have original whole area above the threshold. -/
theorem read_frame_two_large_sides_original
    (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (f : FrameBundle Γ) (D : Set ℍ) (R d L m : ℝ) (M : ℝ≥0∞)
    (hEvent : hasTwoLargeLocalWaistSides D R d L m M (readFrameSurface Γ f)) :
    let := nativeMetric Γ
    ∃ (g a b : PSL2) (c : Classes.Primitive l.group) (x y : ℍ),
      f = frameProjection Γ g ∧ nearbySimpleWaist R d L (reframedSurface Γ g) a ∧
      IsPrimitiveIn Γ.val.group b ∧ IsAxial b ∧ hasSimpleWaistTrace Γ b ∧
      axisSet b = (fun z : ℍ => g • z) '' axisSet a ∧
      Classes.trace l.group c = WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' axisSet b ∧
      InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
        (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) ∧
      Classes.length l.group c ∈ Icc d L ∧
      infDist (frameBase Γ f) (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ R ∧
      singleWaistCrossing (reframedSurface Γ g) a x y ∧
      M < area Γ (waistOpenSide Γ b (g • x)) ∧ M < area Γ (waistOpenSide Γ b (g • y)) := by
  let := nativeMetric Γ
  obtain ⟨a,ha,x,_,y,_,_,_,hCross,hx,hy⟩ := hEvent
  obtain ⟨g,b,c,hf,hPrim,hAx,hSimple,hAxis,hTrace,hc,hLen,hNear⟩ :=
    read_frame_nearby_waist_original Γ l f R d L a ha
  subst f
  simp only [readFrameSurface_projection] at ha hCross hx hy
  refine ⟨g,a,b,c,x,y,rfl,ha,hPrim,hAx,hSimple,hAxis,hTrace,hc,
    hLen.symm ▸ ha.2.2.2.1,hNear,hCross,?_,?_⟩
  · let Δ := reframedSurface Γ g
    let lΔ := CoherentLift.classicalLift (Deck Δ) Δ.property.2
    have hA := waistOpenSideArea_eq_area Δ lΔ a ha.1.1 ha.2.1 x
    rw [← actual_waist_open_side_area_eq_from_frame C Γ g a b hAxis x, ← hA]
    exact hx.trans_le (localWaistSideArea_le Δ a x m)
  · let Δ := reframedSurface Γ g
    let lΔ := CoherentLift.classicalLift (Deck Δ) Δ.property.2
    have hA := waistOpenSideArea_eq_area Δ lΔ a ha.1.1 ha.2.1 y
    rw [← actual_waist_open_side_area_eq_from_frame C Γ g a b hAxis y, ← hA]
    exact hy.trans_le (localWaistSideArea_le Δ a y m)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
