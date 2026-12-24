import Papers.WP.Proof.Geometry.ActualCylinderCompact.Generator
import Papers.WP.Proof.Geometry.ActualCylinderCompact.CompactGG
import Papers.WP.Proof.Geometry.ActualNativeCuffFlux.NativeCuff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff
namespace WP.V5.Stage1.CylinderCompact
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CuffFlux WP.V5.Stage1.CylinderCalibration
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
  (z:ℍ) (hz:B.surface.project z∈carrier B s)
  (N:EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN:N.support=carrier B s) (hNon:2 ≤ s.card ∨ ∃gamma∈s,¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group
  (CorePI1.actualBoundaryCut B hc l s z hz N hN hNon) z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l

/-- Actual SAME original physical cuff, actual component subgroup and
physical period provide the compact tests, integer-orbit partition and
pointwise waist-zero field together. No generator/period/waist matching
is assumed independently of the real boundary-cylinder producer. -/
theorem actual_boundary_cylinder_compact_periods
    (c:graphFaces B hc l s z hz N hN hNon)
    (hC:IsBoundaryFillingCylinder (Q).model (Q).boundary
      (graphFaceRegion B hc l s z hz N hN hNon c))
    (x:ℍ) (hx:OrbitSurface.projection K x∈J '' graphFaceRegion B hc l s z hz N hN hNon c):
    ∃j:Fin (Q).model.boundaries,
      let beta:=(Q).boundary.curve j
      let u:=Classes.representative K beta.down
      let delta:=(deckEquiv K).symm u.deck
      ∃b:K,
        let g:=((b*delta*b⁻¹:K):SL(2,ℝ))
        ∃hg:2 < |Matrix.trace g.val|,
          componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x=Subgroup.zpowers g ∧
          translationLength g=(Q).model.curves.length beta ∧
          (∀R:ℝ,0<R→ ContDiff ℝ (⊤:ℕ∞) (cylinderTest ((Q).model.curves.length beta) R) ∧
            HasCompactSupport (cylinderTest ((Q).model.curves.length beta) R)) ∧
          (∀(k:ℤ)(v:ℍ),waistTime (normalizedPoint g hg (g^k • v))=
            waistTime (normalizedPoint g hg v)+k*(Q).model.curves.length beta) ∧
          (∀v:ℍ,(∑'k:ℤ,periodWeight ((Q).model.curves.length beta)
            (waistTime (normalizedPoint g hg (g^k • v))))=1) ∧
          (∀(R:ℝ)(v:ℍ),(∑'k:ℤ,cylinderTest ((Q).model.curves.length beta) R
            (normalizedPoint g hg (g^k • v)))=radialCutoff (waistRadius (normalizedPoint g hg v)/R)) ∧
          (∀(R t:ℝ),cylinderField ((Q).model.curves.length beta) R
            (normalizedPoint g hg ((b:SL(2,ℝ)) • u.axis t))=0):=by
  obtain ⟨j,b,hg,_shift,hgroup,hperiod,_htrace,haxis,_hder,_hflux⟩:=
    actual_boundary_face_cuff_waist_and_flux B hc l s z hz N hN hNon c hC x hx
  let beta:=(Q).boundary.curve j
  let u:=Classes.representative K beta.down
  let delta:=(deckEquiv K).symm u.deck
  let g:=((b*delta*b⁻¹:K):SL(2,ℝ))
  have hp:translationLength g=(Q).model.curves.length beta:=hperiod
  have hL:0<(Q).model.curves.length beta:=by
    rw [←hperiod]
    exact Classification.translationLength_pos g hg
  refine ⟨j,b,hg,hgroup,hperiod,?_,?_,?_,?_,?_⟩
  · intro R hR
    exact ⟨cylinderTest_contDiff _ R hL hR,cylinderTest_hasCompactSupport _ R hL hR⟩
  · intro k v
    simpa only [hp] using normalized_generator_time g hg k v
  · intro v
    simpa only [hp] using actual_generator_weight_sum_one g hg v
  · intro R v
    simpa only [hp] using actual_generator_cylinderTest_sum g hg R v
  · intro R t
    have hh:=congrArg Prod.fst (haxis t)
    change (normalizedPoint g hg ((b:SL(2,ℝ)) • u.axis t)).re/
      (normalizedPoint g hg ((b:SL(2,ℝ)) • u.axis t)).im=0 at hh
    have hre:(normalizedPoint g hg ((b:SL(2,ℝ)) • u.axis t)).re=0:=
      (div_eq_zero_iff.mp hh).resolve_right (normalizedPoint g hg ((b:SL(2,ℝ)) • u.axis t)).im_ne_zero
    exact cylinderField_zero_on_waist _ R _ hre

end WP.V5.Stage1.CylinderCompact
