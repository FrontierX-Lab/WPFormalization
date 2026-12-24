import Papers.WP.Proof.Geometry.ActualNativeCuffFlux.WaistFlux
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.BoundaryMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CuffFlux
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open StrongTrace NativeFaces NativeFaceMetric NativeFaceConvex CyclicFaces CyclicMetric

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The source-selected physical cuff of the SAME actual boundary face
is the genuine calibration waist. Its original physical period, exact
projected trace, actual coordinate derivative and literal zero flux are
all retained with ONE actual deck conjugator for the selected component.
This proves no Green or exhaustion estimate for the rest of the face. -/
theorem actual_boundary_face_cuff_waist_and_flux
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    ∃ j : Fin (Q).model.boundaries,
      let beta := (Q).boundary.curve j
      let u := Classes.representative K beta.down
      let δ := (deckEquiv K).symm u.deck
      ∃ b : K,
        let g := ((b * δ * b⁻¹ : K) : SL(2,ℝ))
        ∃ hg : 2 < |Matrix.trace g.val|, ∃ shift : ℝ,
          componentGroup K U x = Subgroup.zpowers g ∧
          translationLength g = (Q).model.curves.length beta ∧
          OrbitSurface.projection K '' range (fun t : ℝ => (b : SL(2,ℝ)) • u.axis t) =
            J '' (Q).model.curves.trace beta ∧
          (∀ t, coordinates g hg ((b : SL(2,ℝ)) • u.axis t) = (0,t+shift)) ∧
          (∀ t, HasDerivAt (fun r : ℝ => coordinates g hg ((b : SL(2,ℝ)) • u.axis r)) (0,1) t) ∧
          ∀ a0 b0 : ℝ,
            let cc := fun r : ℝ => coordinates g hg ((b : SL(2,ℝ)) • u.axis r)
            (∫ t in a0..b0, (cc t).1^2/(1+(cc t).1^2)*(deriv cc t).1 + (cc t).1*(deriv cc t).2) = 0 := by
  obtain ⟨j,b,hgroup,hperiod,_hh,_hA,_harea,_hfin,_himage,_hlocal⟩ :=
    actual_boundary_face_physical_metric_area B hc l s z hz N hN hNon c hC x hx
  let beta := (Q).boundary.curve j
  let u := Classes.representative K beta.down
  let δ := (deckEquiv K).symm u.deck
  let g := ((b * δ * b⁻¹ : K) : SL(2,ℝ))
  obtain ⟨hg,shift,he,hd⟩ := represented_conjugate_axis_waist K u b
  have hrange : OrbitSurface.projection K '' range (fun t : ℝ => (b : SL(2,ℝ)) • u.axis t) =
      OrbitSurface.projection K '' range u.axis := by
    ext p
    constructor
    · rintro ⟨q,⟨t,rfl⟩,rfl⟩
      refine ⟨u.axis t,mem_range_self t,?_⟩
      exact (OrbitSurface.projection_smul K b (u.axis t)).symm
    · rintro ⟨q,⟨t,rfl⟩,rfl⟩
      exact ⟨(b : SL(2,ℝ)) • u.axis t,mem_range_self t,OrbitSurface.projection_smul K b (u.axis t)⟩
  have htrace : OrbitSurface.projection K '' range (fun t : ℝ => (b : SL(2,ℝ)) • u.axis t) =
      J '' (Q).model.curves.trace beta := by
    rw [hrange,actual_native_trace_full_orbit B hc l s z hz N hN hNon beta]
    rfl
  refine ⟨j,b,hg,shift,hgroup,hperiod,htrace,he,hd,?_⟩
  intro a0 b0
  have hzero : (fun t : ℝ =>
      (coordinates g hg ((b : SL(2,ℝ)) • u.axis t)).1^2 /
        (1+(coordinates g hg ((b : SL(2,ℝ)) • u.axis t)).1^2)*
        (deriv (fun r : ℝ => coordinates g hg ((b : SL(2,ℝ)) • u.axis r)) t).1 +
      (coordinates g hg ((b : SL(2,ℝ)) • u.axis t)).1*
        (deriv (fun r : ℝ => coordinates g hg ((b : SL(2,ℝ)) • u.axis r)) t).2) = 0 := by
    funext t
    change (coordinates g hg ((b : SL(2,ℝ)) • u.axis t)).1^2 /
      (1+(coordinates g hg ((b : SL(2,ℝ)) • u.axis t)).1^2)*_ +
        (coordinates g hg ((b : SL(2,ℝ)) • u.axis t)).1*_ = 0
    rw [he t]
    exact JointCarrierFlux.cyclic_covector_zero_waist _ _
  change (∫ t in a0..b0, _) = 0
  rw [hzero]
  exact intervalIntegral.integral_zero


end WP.V5.Stage1.CuffFlux
