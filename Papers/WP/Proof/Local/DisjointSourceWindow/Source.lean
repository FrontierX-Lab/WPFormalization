import Papers.WP.Proof.Local.DisjointSourceWindow.Activity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.DisjointSourceWindow
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CarrierCut
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
   (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)


variable (P Q : SupportingPieceClassics B hc)


open WP.V5.Stage1.PhysicalPairCut



/-- The literal ORIGINAL disjoint physical pair sum has an EXACT
all-order actual Window expansion. Both source windows and root caps are
internally derived from R,S,j,k; no represented-event or box premise remains. -/
theorem original_disjoint_pair_all_window_expansion (hR : 0≤R) (hS : 0≤S)
    (hf : Measurable f) (hq : Measurable q) :
    (∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
      if Disjoint Y.val Z.val then
        physicalCarrierFibre B hc h P R j f Y*physicalCarrierFibre B hc h Q S k q Z else 0)=
    ∑'r : ℕ,(r.factorial : ℝ≥0∞)⁻¹*
      ∑'s : Window B r (pairCurveWindow R S j k),
        GlobalPairWindows.windowPairSum B hc h l beta (pairRootCap R S j k) R S j k f q ⟨r,s⟩:=by
  calc
    _=∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
        representedPhysicalProduct (W:=pairCurveWindow R S j k) B hc h l beta
          (pairRootCap R S j k) R S j k f q P Q (Y,Z):=by
      apply tsum_congr
      intro Y
      apply tsum_congr
      intro Z
      exact (represented_product_eq_original_disjoint B hc h l beta R S j k f q P Q hR hS hf hq (Y,Z)).symm
    _=_:=original_physical_pairs_eq_all_ordered_windows B hc h l beta
      (pairRootCap R S j k) R S j k f q P Q hf hq

/-- EXACT finite source expansion, retaining original ordered roots,
shared seams/loops and the single inverse edge factorial. No artificial
physical box, star condition, WP law or additional multiplicity is assumed. -/
theorem original_disjoint_pair_finite_window_expansion (hR : 0≤R) (hS : 0≤S)
    (hf : Measurable f) (hq : Measurable q) :
    (∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
      if Disjoint Y.val Z.val then
        physicalCarrierFibre B hc h P R j f Y*physicalCarrierFibre B hc h Q S k q Z else 0)=
    ∑r∈Finset.range (2*(pairRootCap R S j k+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
      ∑'s : Window B r (pairCurveWindow R S j k),
        GlobalPairWindows.windowPairSum B hc h l beta (pairRootCap R S j k) R S j k f q ⟨r,s⟩:=by
  calc
    _=∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
        representedPhysicalProduct (W:=pairCurveWindow R S j k) B hc h l beta
          (pairRootCap R S j k) R S j k f q P Q (Y,Z):=by
      apply tsum_congr
      intro Y
      apply tsum_congr
      intro Z
      exact (represented_product_eq_original_disjoint B hc h l beta R S j k f q P Q hR hS hf hq (Y,Z)).symm
    _=_:=original_physical_pairs_eq_finite_ordered_windows B hc h l beta
      (pairRootCap R S j k) R S j k f q P Q hf hq

end WP.V5.Stage1.DisjointSourceWindow
