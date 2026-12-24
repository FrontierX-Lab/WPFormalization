import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.Spatial

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairSigned
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.SignedRecords WP.V5.BoundedCodes WP.V5.Local.SupportConjugation

/-- The literal original physical-carrier pair SIGNED sum. Each factor
is the existing ambient fixed-physical-support signed frame integral;
the same disjoint open images are retained. Absolute summability is
proved separately, rather than built into this definition as a field. -/
def physicalSignedPairSum (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
    (h:DeckRegularity B.surface)(SP:SupportingPieceClassics B hc)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ)(q:(Fin k→PSL2)→ℝ):ℝ:=
  ∑'YZ:CarrierImage B hc SP×CarrierImage B hc SP,
    if Disjoint YZ.1.val YZ.2.val then
      physicalSignedCarrierFibre B hc h SP R j f YZ.1*
        physicalSignedCarrierFibre B hc h SP S k q YZ.2 else 0

end WP.V5.Stage1.PairSigned
