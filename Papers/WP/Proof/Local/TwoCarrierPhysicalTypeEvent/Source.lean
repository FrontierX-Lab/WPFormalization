import Papers.WP.Proof.Local.TwoCarrierPhysicalTypeEvent.Reduction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypeEvent
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance typeEventSourceDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typeEventSourceFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

open WP.V5.Stage1.PhysicalPairCut

open WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PairTypedSupport WP.V5.Stage1.PairFixedTypes
open WP.V5.Local.CutSlot

open WP.V5.Stage1.DisjointSourceWindow

/-- The geometry-only original type event already forces disjoint
actual interiors; no artificial disjointness or root selector is added. -/
theorem bare_types_disjoint (k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q)
    (ht:BarePhysicalPairType B hc l beta k1 k2 typeGenus typeCusps P Q YZ):
    Disjoint YZ.1.val YZ.2.val:=by
  obtain ⟨r,kappa,hi,hs,hd,roots,hRoots,_hCover,_hMatches,_hk1,_hk2,hImages⟩:=ht
  rw [hImages.1,hImages.2]
  exact WP.V5.Stage1.NonzeroCommonCut.distinct_actual_child_images_disjoint B hc l beta kappa hi hs hd
    (roots 0) (roots 1) (fun hh=>(by decide:(0:Fin 2)≠1) (hRoots hh))

/-- The original physical pair contribution is unchanged by imposing
or removing the source short-length/root-budget event. The proof uses
nonzero source activity; no event equivalence is asserted on inactive pairs. -/
theorem physical_type_weight_eq_source_event (k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    (if BarePhysicalPairType B hc l beta k1 k2 typeGenus typeCusps P Q YZ then
      physicalProduct B hc h P Q R S j k f q YZ else 0)=
    if TypedRepresentedPhysicalPair (W:=pairCurveWindow R S j k) B hc l beta
        (pairRootCap R S j k) k1 k2 typeGenus typeCusps P Q YZ then
      physicalProduct B hc h P Q R S j k f q YZ else 0:=by
  by_cases hn:physicalProduct B hc h P Q R S j k f q YZ=0
  · simp only [hn,ite_self]
  · have he:BarePhysicalPairType B hc l beta k1 k2 typeGenus typeCusps P Q YZ↔
        TypedRepresentedPhysicalPair (W:=pairCurveWindow R S j k) B hc l beta
          (pairRootCap R S j k) k1 k2 typeGenus typeCusps P Q YZ:=
      ⟨bare_implies_represented_of_nonzero B hc h l beta k1 k2 typeGenus typeCusps P Q YZ
        R S hR hS j k f hf q hq hn,
       represented_implies_bare B hc l beta (pairRootCap R S j k) k1 k2 typeGenus typeCusps P Q YZ⟩
    rw [he]

/-- Fixed ordered GEOMETRIC carrier types in the original physical
fibre product have the exact actual finite Window expansion. The physical
type predicate is independent of every window, test and root budget. -/
theorem original_fixed_types_physical_window_expansion (k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    (∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,
      if BarePhysicalPairType B hc l beta k1 k2 typeGenus typeCusps P Q (Y,Z) then
        physicalProduct B hc h P Q R S j k f q (Y,Z) else 0)=
    ∑r∈Finset.range (2*(pairRootCap R S j k+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑'s:Window B r (pairCurveWindow R S j k),
        typedWindowPairSum B hc h l beta (pairRootCap R S j k) k1 k2 typeGenus typeCusps R S j k f q ⟨r,s⟩:=by
  calc
    _=∑'Y:CarrierImage B hc P,∑'Z:CarrierImage B hc Q,
      if TypedRepresentedPhysicalPair (W:=pairCurveWindow R S j k) B hc l beta
          (pairRootCap R S j k) k1 k2 typeGenus typeCusps P Q (Y,Z) then
        physicalProduct B hc h P Q R S j k f q (Y,Z) else 0:=by
      apply tsum_congr
      intro Y
      apply tsum_congr
      intro Z
      exact physical_type_weight_eq_source_event B hc h l beta k1 k2 typeGenus typeCusps P Q (Y,Z)
        R S hR hS j k f hf q hq
    _=_:=original_typed_physical_pairs_eq_finite_ordered_windows B hc h l beta
      (pairRootCap R S j k) k1 k2 typeGenus typeCusps P Q R S j k f hf q hq

end WP.V5.Stage1.PairTypeEvent
