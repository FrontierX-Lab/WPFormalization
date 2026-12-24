import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.Zero
import Papers.WP.Proof.Local.CarrierIntegrability.Source

/-! The computed native signed fibre is coupled to the LITERAL original
ambient fixed-physical-carrier signed integral, with actual integrability
and NN positive/negative parts proved first on the same measures. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.V5.CutFullSupport WP.V5.CarrierRootedCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport
open WP.V5.Local.WordLines WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.Local.CarrierIntegrability
open WP.V5.Local.CarrierPartition
open WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (SP:SupportingPieceClassics B hc)

/-- Original ambient frame law and original fixed physical support event.
This is not Huang's one-curve carrier functional or a substitute model. -/
def physicalSignedCarrierFibre (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ) (Y:CarrierImage B hc SP) : ℝ:=
  ∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j
    (ambientPhysicalTupleSubset B hc h SP Y.val j)
    (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr
      ∂frameMeasure (sourceGroup B.surface h)

/-- The original complete cut record selects the same physical carrier. -/
theorem carrier_record_image_eq (Y : CarrierImage B hc SP) :
    let q := carrierRecord B hc l beta SP Y
    let Q := recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
    Q.point '' intrinsicInterior Q.model = Y.val :=
  (selectedRoot_image B hc l beta SP Y).symm.trans (normalized_image B hc l SP Y)

/-- NN equality for this SAME original carrier and its canonical complete
boundary cut. It holds before choosing R,j,f. -/
theorem native_carrier_nn_eq (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (Y:CarrierImage B hc SP) :
    actualFibre R j f (starGroup B hc l beta h (carrierRecord B hc l beta SP Y))=
      physicalCarrierFibre B hc h SP R j f Y :=
  carrierNativeFibre_eq_physical B hc h l beta SP R j f hf Y

include l beta in
/-- SAME-Y actual absolute finiteness, signed integrability and exact NN
parts. The native producer discharges absolute finiteness internally. -/
theorem physical_carrier_window_parts (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:WindowTuple R j→ℝ) (hf:Measurable f) (C:ℝ) (hC:0≤C) (hfC:∀a,|f a|≤C)
    (Y:CarrierImage B hc SP) :
    physicalCarrierFibre B hc h SP R j (fun a=>ENNReal.ofReal |extendWindowTest f a|) Y≠⊤ ∧
    Integrable (signedQuotientTupleSum (sourceGroup B.surface h) R j
      (ambientPhysicalTupleSubset B hc h SP Y.val j)
      (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) (extendWindowTest f))
      (frameMeasure (sourceGroup B.surface h)) ∧
    physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y=
      (physicalCarrierFibre B hc h SP R j (fun a=>ENNReal.ofReal (extendWindowTest f a)) Y).toReal-
      (physicalCarrierFibre B hc h SP R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) Y).toReal := by
  have hp:=actual_star_window_parts B hc h l beta (carrierRecord B hc l beta SP Y) R hR j f hf C hC hfC
  have hm:=measurable_extendWindowTest f hf
  have habs:physicalCarrierFibre B hc h SP R j (fun a=>ENNReal.ofReal |extendWindowTest f a|) Y≠⊤:=by
    rw [←native_carrier_nn_eq B hc h l beta SP R j _ hm.abs.ennreal_ofReal Y]
    exact hp.1
  have hparts:=signed_integral_parts (sourceGroup B.surface h) R j
    (ambientPhysicalTupleSubset B hc h SP Y.val j)
    (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) (extendWindowTest f) hm
    (frameMeasure (sourceGroup B.surface h)) habs
  exact ⟨habs,hparts⟩

/-- Actual native full-support I_f of this preassigned cut equals the
literal original physical carrier signed fibre; no equality field/box is
assumed, and no default zero replaces integrability. -/
theorem native_carrier_signed_eq_physical (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:WindowTuple R j→ℝ) (hf:Measurable f) (C:ℝ) (hC:0≤C) (hfC:∀a,|f a|≤C)
    (Y:CarrierImage B hc SP) :
    signedFibre (starGroup B hc l beta h (carrierRecord B hc l beta SP Y)) R j (extendWindowTest f)=
      physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y := by
  have hp:=actual_star_window_parts B hc h l beta (carrierRecord B hc l beta SP Y) R hR j f hf C hC hfC
  have hphys:=physical_carrier_window_parts B hc h l beta SP R hR j f hf C hC hfC Y
  have hm:=measurable_extendWindowTest f hf
  rw [hp.2.2,hphys.2.2,
    native_carrier_nn_eq B hc h l beta SP R j _ hm.ennreal_ofReal Y,
    native_carrier_nn_eq B hc h l beta SP R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) hm.neg.ennreal_ofReal Y]

end WP.V5.SignedRecords
