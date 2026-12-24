import Papers.WP.Proof.Local.BoundedCarrierCodes.Physical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.PhysicalPairs
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.CarrierRootedCut WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- The existing genuine active equivalence uses the SAME original carrier
record, without a second record owner or a new encoding definition. -/
theorem physical_active_equiv_record (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (Y : PhysicalActiveCarrier B hc h SP R j f) :
    (physicalActiveCarrierEquiv B hc h l beta SP R hR j f hf Y).val=
      carrierRecord B hc l beta SP Y.val:=rfl

/-- Exact physical image is preserved under the original active equivalence,
so arbitrary set interactions can be transported pointwise. No Borel choice
principle is postulated or used. -/
theorem physical_active_equiv_image (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (Y : PhysicalActiveCarrier B hc h SP R j f) :
    codeImage B hc l (starRawCode B hc l beta
      (physicalActiveCarrierEquiv B hc h l beta SP R hR j f hf Y).val)=Y.val.val:=by
  rw [physical_active_equiv_record,starRawCode_carrierRecord,codeImage_carrierCode]

/-- The associated coefficient is the literal ORIGINAL physical frame
integral, not an independently supplied native fibre value. -/
theorem physical_active_equiv_fibre (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (Y : PhysicalActiveCarrier B hc h SP R j f) :
    starFibre B hc l beta h R j f
      (physicalActiveCarrierEquiv B hc h l beta SP R hR j f hf Y).val=
      physicalCarrierFibre B hc h SP R j f Y.val:=by
  rw [physical_active_equiv_record]
  exact carrierNativeFibre_eq_physical B hc h l beta SP R j f hf Y.val

end WP.V5.Stage1.PhysicalPairs
