import Papers.WP.Proof.Local.ActualWindowRecords.OverRecord
import Papers.WP.Proof.Critical.TrueCutRecording.Finite

/-! The exact r! EDGE-LABELLING multiplicity of actual ordered Windows
above a SAME original native record. This is not a slot/loop/orbifold
factor: those independent symmetries remain explicitly separate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.WindowRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.SupportConjugation WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance factorialDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance factorialFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (q:StarRecord B hc l beta)

/-- Actual original Window fibre above this preassigned physical catalogue. -/
abbrev RecordWindows (W:ℝ) :=
  {s:Window B q.catalogue.card W // windowCatalogue B s=q.catalogue}

theorem actual_record_windows_card (W:ℝ) (hShort:q.catalogue⊆B.curves.short W) :
    Nat.card (RecordWindows B hc l beta q W)=q.catalogue.card.factorial :=
  actual_window_catalogue_fibre_card B ⟨q.catalogue,hShort,q.simple,q.disjoint⟩ rfl

def orderedRecordNN (W R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞)
    (s:RecordWindows B hc l beta q W) : ℝ≥0∞ :=
  actualFibre R j f (actualComponentCoreGroup B hc h l
    (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
    (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta
    (windowRootOverRecord B hc l beta q s.val s.property))

theorem orderedRecordNN_eq (W R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞)
    (s:RecordWindows B hc l beta q W) :
    orderedRecordNN B hc h l beta q W R j f s=starFibre B hc l beta h R j f q :=
  actual_window_nn_over_record B hc h l beta q s.val s.property R j f

theorem actual_record_edge_factorial (W:ℝ) (hShort:q.catalogue⊆B.curves.short W)
    (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) :
    (∑'s:RecordWindows B hc l beta q W,orderedRecordNN B hc h l beta q W R j f s)=
      (q.catalogue.card.factorial:ℝ≥0∞)*starFibre B hc l beta h R j f q := by
  rw [tsum_fintype]
  simp_rw [orderedRecordNN_eq]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Nat.card_eq_fintype_card,actual_record_windows_card B hc l beta q W hShort]

/-- Actual NN activity supplies shortness for EVERY preassigned true
record. The R,j-only window is a conclusion, not a new box premise. -/
theorem contributing_record_short (SP:SupportingPieceClassics B hc)
    (R:ℝ) (hR:0≤R) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (hn:starFibre B hc l beta h R j f q≠0) :
    q.catalogue⊆B.curves.short (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) := by
  obtain ⟨Y,hY,_⟩:=nonzero_star_unique_short_carrier B hc l beta h SP R hR j f hf q hn
  have hcat:=congrArg StarRecord.catalogue hY
  change boundaryCatalogue B (normalizedPiece B hc l SP Y.val)=q.catalogue at hcat
  rw [←hcat]
  exact Y.property

/-- The actual ordered-edge factorial identity with NO physical box
premise. Zero terms are proved zero on both sides; nonzero terms internally
supply the universal window and preserve the SAME original component. -/
theorem universal_actual_record_edge_factorial (SP:SupportingPieceClassics B hc)
    (R:ℝ) (hR:0≤R) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    (∑'s:RecordWindows B hc l beta q (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      orderedRecordNN B hc h l beta q (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) R j f s)=
      (q.catalogue.card.factorial:ℝ≥0∞)*starFibre B hc l beta h R j f q := by
  by_cases hn:starFibre B hc l beta h R j f q=0
  · simp_rw [orderedRecordNN_eq,hn]
    simp
  · exact actual_record_edge_factorial B hc h l beta q _
      (contributing_record_short B hc h l beta q SP R hR j f hf hn) R j f

/-- The literal signed frame value has the same exact enumeration count
on each genuine finite physical window. This is an equality, not an
unproved assertion of Bochner integrability. -/
theorem actual_record_signed_edge_factorial (W:ℝ) (hShort:q.catalogue⊆B.curves.short W)
    (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ) :
    (∑'s:RecordWindows B hc l beta q W,
      signedFibre (actualComponentCoreGroup B hc h l
        (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
        (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val) beta
        (windowRootOverRecord B hc l beta q s.val s.property)) R j f)=
      (q.catalogue.card.factorial:ℝ)*signedFibre (starGroup B hc l beta h q) R j f := by
  rw [tsum_fintype]
  simp_rw [actual_window_signed_over_record]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Nat.card_eq_fintype_card,actual_record_windows_card B hc l beta q W hShort]

end WP.V5.WindowRecords
