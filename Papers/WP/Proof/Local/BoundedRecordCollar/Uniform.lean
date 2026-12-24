import Papers.WP.Proof.Local.BoundedRecordCollar.NativeTube
import Papers.WP.Proof.Local.TwoRootUnfold.CollarBound

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.BoundedRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport
open WP.V5.Local.FiberLocalization WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.BoundedCarrierCount
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc)

/-- A uniform physical area budget for the SAME preassigned actual record
collar. No carrier diameter or perimeter-from-image assertion is used. -/
theorem actual_bounded_record_tube_area_le (A W : ℝ) (hW : 0≤W)
    (Y : PhysicalBoundedCarrier B hc SP A W) :
    let q:=carrierRecord B hc l beta SP Y.val
    let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
    let Gamma:=(starGroup B hc l beta h q).val
    ∃hDeck : sourceDeck S=Gamma.val.group,∀rho : ℝ,0≤rho →
      area Gamma (coreNeighborhood Gamma S.domain (source_core_invariant S Gamma hDeck) rho)≤
        ENNReal.ofReal A+ENNReal.ofReal
          (((WP.V5.Stage1.JointTopology.eulerCap A+2 : ℕ) : ℝ)*W*Real.sinh rho) :=by
  let q:=carrierRecord B hc l beta SP Y.val
  obtain ⟨hDeck,hTube⟩:=actual_record_tube_area B hc l beta h q
  refine ⟨hDeck,?_⟩
  intro rho hrho
  rw [hTube rho hrho]
  exact add_le_add (actual_record_piece_area_le B hc l beta SP A W Y)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (actual_record_piece_perimeter_le B hc l beta SP A W hW Y) (Real.sinh_nonneg_iff.mpr hrho)))

/-- TWO roots are integrated over the literal product of this one actual
record collar. Uniform test bound and genuine normalized angle mass give
the square of its physical budget, without a root-distance/diameter claim. -/
theorem actual_bounded_record_two_root_collar_integral_le (A W : ℝ) (hW : 0≤W)
    (Y : PhysicalBoundedCarrier B hc SP A W) :
    let q:=carrierRecord B hc l beta SP Y.val
    let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
    let Gamma:=(starGroup B hc l beta h q).val
    ∃hDeck : sourceDeck S=Gamma.val.group,∀rho : ℝ,0≤rho →
      ∀(F : FrameBundle Gamma×FrameBundle Gamma→ℝ≥0∞) (C : ℝ≥0∞),
      (∀x y,F (x,y)≤C) →
      let E:=frameBase Gamma ⁻¹' coreNeighborhood Gamma S.domain (source_core_invariant S Gamma hDeck) rho
      (∫⁻x,∫⁻y,(E×ˢE).indicator F (x,y) ∂frameMeasure Gamma ∂frameMeasure Gamma)≤
        C*(ENNReal.ofReal A+ENNReal.ofReal
          (((WP.V5.Stage1.JointTopology.eulerCap A+2 : ℕ) : ℝ)*W*Real.sinh rho))^2 :=by
  let q:=carrierRecord B hc l beta SP Y.val
  let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
  let Gamma:=(starGroup B hc l beta h q).val
  obtain ⟨hDeck,hTube⟩:=actual_bounded_record_tube_area_le B hc l beta h SP A W hW Y
  refine ⟨hDeck,?_⟩
  intro rho hrho F C hF
  exact (TwoRootUnfold.two_root_core_collar_integral_bound Gamma S.domain
    (source_core_invariant S Gamma hDeck) rho F C hF).trans
      (mul_le_mul' le_rfl (pow_le_pow_left' (hTube rho hrho) 2))

end WP.V5.Stage1.BoundedRecord
