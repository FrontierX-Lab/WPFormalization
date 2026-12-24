import Papers.WP.Proof.Local.PhysicalPairCut.Catalogue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PhysicalPairCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}
  (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)


variable (P Q : SupportingPieceClassics B hc)


/-- This explicit original physical event is representability by one
ACTUAL short cut and two eligible true children. Its eventual equivalence
with a source window/budget event is a separate OWN obligation. -/
def RepresentedPhysicalPair (YZ : CarrierImage B hc P×CarrierImage B hc Q) : Prop:=
  ∃F : ShortCatalogue B W,CatalogueAssociation B hc l beta M P Q F YZ

/-- Exact original physical pair value with the literal represented event. -/
def representedPhysicalProduct (YZ : CarrierImage B hc P×CarrierImage B hc Q) : ℝ≥0∞:=
  if RepresentedPhysicalPair (W:=W) B hc l beta M P Q YZ then
    physicalProduct B hc h P Q R S j k f q YZ else 0

/-- Fixed-catalogue actual pair sum equals the original physical sum,
with the association indicator kept explicitly visible. -/
theorem cataloguePairSum_eq_original_physical (F : ShortCatalogue B W)
    (hf : Measurable f) (hq : Measurable q) :
    GlobalPairWindows.cataloguePairSum B hc h l beta M R S j k f q F=
      ∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
        if CatalogueAssociation B hc l beta M P Q F (Y,Z) then
          physicalProduct B hc h P Q R S j k f q (Y,Z) else 0:=by
  exact actual_cut_pair_sum_eq_original_physical_pairs B hc l beta
    (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1)
    (nativeEdges_disjoint B hc l F.val F.property.2.2) h M P Q R S j k f q hf hq

/-- Once-only full catalogue incidence, proved even for zero or infinite
physical values. No counting estimate, summability or selection field is used. -/
theorem physical_catalogue_indicator_tsum (YZ : CarrierImage B hc P×CarrierImage B hc Q) :
    (∑'F : ShortCatalogue B W,if CatalogueAssociation B hc l beta M P Q F YZ then
      physicalProduct B hc h P Q R S j k f q YZ else 0)=
    representedPhysicalProduct (W:=W) B hc h l beta M R S j k f q P Q YZ:=by
  by_cases hp : RepresentedPhysicalPair (W:=W) B hc l beta M P Q YZ
  · obtain ⟨F,hF⟩:=hp
    calc
      _=(if CatalogueAssociation B hc l beta M P Q F YZ then
          physicalProduct B hc h P Q R S j k f q YZ else 0):=by
        apply tsum_eq_single F
        intro G hG
        exact ite_eq_right (fun hGG=>hG (catalogue_association_unique B hc l beta M P Q G F YZ hGG hF))
      _=_:=by rw [ite_eq_left hF,representedPhysicalProduct,ite_eq_left ⟨F,hF⟩]
  · have hno (F : ShortCatalogue B W) : ¬CatalogueAssociation B hc l beta M P Q F YZ:=
      fun hF=>hp ⟨F,hF⟩
    simp only [ite_eq_right (hno _),tsum_zero,representedPhysicalProduct,ite_eq_right hp]

/-- The ALL physical catalogue sum counts every represented ORIGINAL
ordered pair exactly once. Both original physical fibre factors are intact. -/
theorem all_catalogue_pair_sum_eq_original_physical (hf : Measurable f) (hq : Measurable q) :
    (∑'F : ShortCatalogue B W,GlobalPairWindows.cataloguePairSum B hc h l beta M R S j k f q F)=
      ∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
        representedPhysicalProduct (W:=W) B hc h l beta M R S j k f q P Q (Y,Z):=by
  simp_rw [cataloguePairSum_eq_original_physical B hc h l beta M R S j k f q P Q _ hf hq]
  calc
    _=∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,∑'F : ShortCatalogue B W,
        if CatalogueAssociation B hc l beta M P Q F (Y,Z) then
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
      exact physical_catalogue_indicator_tsum B hc h l beta M R S j k f q P Q (Y,Z)

/-- Exact ALL-order inverse-r! actual Window expansion of ORIGINAL
physical pairs, with the actual represented event stated openly. No WP,
slot quotient, source activity unboxing or variance limit is claimed here. -/
theorem original_physical_pairs_eq_all_ordered_windows (hf : Measurable f) (hq : Measurable q) :
    (∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
      representedPhysicalProduct (W:=W) B hc h l beta M R S j k f q P Q (Y,Z))=
    ∑'r : ℕ,(r.factorial : ℝ≥0∞)⁻¹*∑'s : Window B r W,
      GlobalPairWindows.windowPairSum B hc h l beta M R S j k f q ⟨r,s⟩:=by
  exact (all_catalogue_pair_sum_eq_original_physical B hc h l beta M R S j k f q P Q hf hq).symm.trans
    (GlobalPairWindows.actual_inverse_factorial_ordered_pair_cut_sum B hc h l beta M R S j k f q).symm

/-- The same exact original physical pair formula uses only the true
finite original orders forced by eligible-edge conservation. -/
theorem original_physical_pairs_eq_finite_ordered_windows (hf : Measurable f) (hq : Measurable q) :
    (∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
      representedPhysicalProduct (W:=W) B hc h l beta M R S j k f q P Q (Y,Z))=
    ∑r∈Finset.range (2*(M+2)+1),(r.factorial : ℝ≥0∞)⁻¹*∑'s : Window B r W,
      GlobalPairWindows.windowPairSum B hc h l beta M R S j k f q ⟨r,s⟩:=by
  exact (all_catalogue_pair_sum_eq_original_physical B hc h l beta M R S j k f q P Q hf hq).symm.trans
    (GlobalPairWindows.actual_inverse_factorial_ordered_pair_cut_sum_finite B hc h l beta M R S j k f q).symm

end WP.V5.Stage1.PhysicalPairCut
