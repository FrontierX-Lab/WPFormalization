import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Objects
import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.Parts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedSigned
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.SignedRecords WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.PairTypeEvent WP.V5.Stage1.PairSigned WP.V5.RawFibre
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)
 (SP:SupportingPieceClassics B hc)(k1 k2:ℕ)(tg ta:Fin 2→ℕ)

/-- Actual signed fibre products at the two ordered geometric types.
This is a literal physical sum, not a definition by polarization. -/
def physicalTypedSignedPairSum (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ)(q:(Fin k→PSL2)→ℝ):ℝ:=
  ∑'YZ:CarrierImage B hc SP×CarrierImage B hc SP,
    if BarePhysicalPairType B hc l beta k1 k2 tg ta SP SP YZ then
      physicalSignedCarrierFibre B hc h SP R j f YZ.1*
        physicalSignedCarrierFibre B hc h SP S k q YZ.2 else 0

def physicalTypedNNPairMass (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞):ℝ≥0∞:=
  ∑'YZ:CarrierImage B hc SP×CarrierImage B hc SP,
    if BarePhysicalPairType B hc l beta k1 k2 tg ta SP SP YZ then
      physicalCarrierFibre B hc h SP R j f YZ.1*
        physicalCarrierFibre B hc h SP S k q YZ.2 else 0

theorem typed_mass_le_disjoint_mass (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞):
    physicalTypedNNPairMass B hc h l beta SP k1 k2 tg ta R S j k f q≤
      physicalNNPairMass B hc h SP R S j k f q:=by
  apply ENNReal.tsum_le_tsum
  intro YZ
  by_cases ht:BarePhysicalPairType B hc l beta k1 k2 tg ta SP SP YZ
  · simp only [ite_eq_left ht,ite_eq_left (bare_types_disjoint B hc l beta k1 k2 tg ta SP SP YZ ht)]
    exact le_rfl
  · simp only [ite_eq_right ht]
    exact bot_le

end WP.V5.Stage1.PairTypedSigned
