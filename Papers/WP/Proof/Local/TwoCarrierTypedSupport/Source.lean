import Papers.WP.Proof.Local.TwoCarrierTypedSupport.AllWindows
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
local instance typedSourceDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedSourceFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

open WP.V5.Stage1.PhysicalPairCut

variable (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)(P Q:SupportingPieceClassics B hc)


open WP.V5.Stage1.PairTypedChild

/-- The actual original physical pair sum with its transparent true
cut/type event equals the ALL-order original typed Window expansion.
Every edge enumeration contributes its literal 1/r!, also for r=0. -/
theorem original_typed_physical_pairs_eq_all_ordered_windows
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    (∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,
      if TypedRepresentedPhysicalPair (W:=W) B hc l beta M k1 k2 typeGenus typeCusps P Q (Y,Z) then
        physicalProduct B hc h P Q R S j k f q (Y,Z) else 0)=
    ∑'r:ℕ,(r.factorial:ℝ≥0∞)⁻¹*∑'s:Window B r W,
      typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,s⟩:=by
  exact (all_typed_catalogues_eq_original_physical (W:=W) B hc h l beta M k1 k2 typeGenus typeCusps P Q
    R S j k f hf q hq).symm.trans
      (actual_typed_inverse_factorial_ordered_pair_cut_sum (W:=W) B hc h l beta M k1 k2 typeGenus typeCusps
        R S j k f q).symm

/-- The same actual typed physical sum has the genuine finite source
order cap forced by actual edge incidence and the two root complexities. -/
theorem original_typed_physical_pairs_eq_finite_ordered_windows
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    (∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,
      if TypedRepresentedPhysicalPair (W:=W) B hc l beta M k1 k2 typeGenus typeCusps P Q (Y,Z) then
        physicalProduct B hc h P Q R S j k f q (Y,Z) else 0)=
    ∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*∑'s:Window B r W,
      typedWindowPairSum B hc h l beta M k1 k2 typeGenus typeCusps R S j k f q ⟨r,s⟩:=by
  exact (all_typed_catalogues_eq_original_physical (W:=W) B hc h l beta M k1 k2 typeGenus typeCusps P Q
    R S j k f hf q hq).symm.trans
      (actual_typed_inverse_factorial_ordered_pair_cut_sum_finite (W:=W) B hc h l beta M k1 k2 typeGenus typeCusps
        R S j k f q).symm

end WP.V5.Stage1.PairTypedSupport
