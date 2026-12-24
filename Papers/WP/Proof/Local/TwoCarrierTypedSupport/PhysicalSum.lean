import Papers.WP.Proof.Local.TwoCarrierTypedSupport.WindowCatalogue
import Papers.WP.Proof.Local.TwoCarrierTypedSupport.Catalogues
import Papers.WP.Proof.Local.PhysicalPairCut.AllCatalogues

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance typedAllCatalogueDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedAllCatalogueFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

open WP.V5.Stage1.PhysicalPairCut

variable (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)(P Q:SupportingPieceClassics B hc)


/-- The exact genuine support bijection supplies the physical meaning
of the type-filtered catalogue sum, with zero and infinite weights intact. -/
theorem typed_catalogue_eq_original_physical (F:ShortCatalogue B W)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    typedCataloguePairSum B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q=
      ∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,
        if TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q F (Y,Z) then
          physicalProduct B hc h P Q R S j k f q (Y,Z) else 0:=by
  exact actual_typed_cut_pair_sum_eq_original_physical B hc l beta
    (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1) (nativeEdges_disjoint B hc l F.val F.property.2.2)
    h M k1 k2 typeGenus typeCusps P Q R S j k f q hf hq

/-- ALL physical catalogues count each represented original typed pair
exactly once; this is an equality, not an orbit-count upper bound. -/
theorem all_typed_catalogues_eq_original_physical
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    (∑'F:ShortCatalogue B W,typedCataloguePairSum B hc l beta F h M k1 k2 typeGenus typeCusps R S j k f q)=
      ∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,
        if TypedRepresentedPhysicalPair (W:=W) B hc l beta M k1 k2 typeGenus typeCusps P Q (Y,Z) then
          physicalProduct B hc h P Q R S j k f q (Y,Z) else 0:=by
  simp_rw [typed_catalogue_eq_original_physical B hc h l beta M k1 k2 typeGenus typeCusps P Q _ R S j k f hf q hq]
  calc
    _=∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,∑'F:ShortCatalogue B W,
        if TypedCatalogueAssociation B hc l beta M k1 k2 typeGenus typeCusps P Q F (Y,Z) then
          physicalProduct B hc h P Q R S j k f q (Y,Z) else 0:=by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro Y
      exact ENNReal.tsum_comm
    _=_:=by
      apply tsum_congr
      intro Y
      apply tsum_congr
      intro Z
      exact typed_catalogue_indicator_tsum B hc l beta M k1 k2 typeGenus typeCusps P Q (Y,Z)
        (physicalProduct B hc h P Q R S j k f q (Y,Z))

end WP.V5.Stage1.PairTypedSupport
