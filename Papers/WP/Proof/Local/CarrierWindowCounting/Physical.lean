import Papers.WP.Proof.Local.CarrierWindowCounting.Factorial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.CarrierWindowCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.RootedWindows WP.V5.CutSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance physicalCountDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance physicalCountFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)

/-- ALL short/legal records are counted by the actual rooted Window sums
with their exact inverse edge factorials. The finite r<=M+2 cutoff is
DERIVED from star incidence; no tuple/nonzero-fibre premise is present. -/
theorem bounded_star_card_eq_ordered_window_count (M : ℕ) (W : ℝ) :
    (Nat.card (BoundedStarRecord B hc l beta M W) : ℝ≥0∞) =
      ∑r∈Finset.range (M+3), (r.factorial : ℝ≥0∞)⁻¹ *
        ∑'s : Window B r W, ((eligibleRoots (descriptor B hc l beta s) M).card : ℝ≥0∞) := by
  classical
  let : Finite (BoundedStarRecord B hc l beta M W) := boundedStarRecord_finite B hc l beta M W
  let : Fintype (BoundedStarRecord B hc l beta M W) := Fintype.ofFinite _
  have hcard : (Nat.card (BoundedStarRecord B hc l beta M W) : ℝ≥0∞) =
      ∑'q : StarRecord B hc l beta,
        if q.catalogue⊆B.curves.short W ∧ q.root∈eligibleRoots
          (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M then 1 else 0 := by
    calc
      _ = ∑'_q : BoundedStarRecord B hc l beta M W,(1 : ℝ≥0∞) := by
        simp [tsum_fintype,Nat.card_eq_fintype_card]
      _ = _ := by
        change (∑'_q : {q : StarRecord B hc l beta // q.catalogue⊆B.curves.short W ∧
          q.root∈eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M},
          (1 : ℝ≥0∞)) = _
        have ht := tsum_subtype {q : StarRecord B hc l beta | q.catalogue⊆B.curves.short W ∧
          q.root∈eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M}
          (fun _ => (1 : ℝ≥0∞))
        simpa only [Set.coe_ofPred,Set.indicator_apply,Set.mem_ofPred_eq] using ht
  have havg (r : ℕ) :
      (r.factorial : ℝ≥0∞)⁻¹ *
        (∑'s : Window B r W,((eligibleRoots (descriptor B hc l beta s) M).card : ℝ≥0∞)) =
      ∑'q : StarRecord B hc l beta,
        if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W ∧
          q.root∈eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M
        then 1 else 0 := by
    rw [actual_eligible_window_root_count_factorial,←mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero r)
        (ENNReal.natCast_ne_top _),one_mul]
  simp_rw [havg]
  rw [hcard]
  symm
  calc
    _ = ∑'q : StarRecord B hc l beta, ∑r∈Finset.range (M+3),
        if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W ∧
          q.root∈eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M
        then (1 : ℝ≥0∞) else 0 :=
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ = _ := by
      apply tsum_congr
      intro q
      by_cases hq : q.catalogue⊆B.curves.short W ∧ q.root∈eligibleRoots
          (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M
      · have he : q.catalogue.card≤M+2 := bounded_star_record_edge_count B hc l beta M W ⟨q,hq⟩
        rw [Finset.sum_eq_single q.catalogue.card]
        · rw [ite_eq_left ⟨rfl,hq⟩,ite_eq_left hq]
        · intro r _hr hne
          simp only [Ne.symm hne, false_and,ite_false]
        · intro hn
          exact (hn (Finset.mem_range.mpr (by omega))).elim
      · simp only [hq,and_false,ite_false,Finset.sum_const_zero]

/-- The ORIGINAL geometrically bounded physical carrier family is bounded
by these actual ordered cuts, including EVERY actual root and exact r!.
No desired WP count, enumeration completeness or counting field is assumed. -/
theorem physical_carrier_count_le_ordered_window_count
    (SP : SupportingPieceClassics B hc) (A W : ℝ) :
    (Nat.card (PhysicalBoundedCarrier B hc SP A W) : ℝ≥0∞) ≤
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap A+3),
        (r.factorial : ℝ≥0∞)⁻¹ *
          ∑'s : Window B r W,
            ((eligibleRoots (descriptor B hc l beta s) (WP.V5.Stage1.JointTopology.eulerCap A)).card : ℝ≥0∞) := by
  rw [←bounded_star_card_eq_ordered_window_count]
  exact_mod_cast physical_carrier_count_le_bounded_star_records B hc l beta SP A W

end WP.V5.Stage1.CarrierWindowCount
