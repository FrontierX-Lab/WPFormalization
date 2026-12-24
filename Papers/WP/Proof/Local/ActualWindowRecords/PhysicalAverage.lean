import Papers.WP.Proof.Local.ActualWindowRecords.Factorial
import Papers.WP.Proof.Local.ActualWindowRecords.RootCovariance

/-! Actual ordered-edge averages for the FULL original physical carrier
NN sum. Every omitted root term is genuinely zero. The remaining
slot/loop/orbifold conversion is not conflated with this edge r! factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.WindowRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CutSupport WP.V5.CutFullSupport WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (SP:SupportingPieceClassics B hc) (R:ℝ) (hR:0≤R) (j:ℕ)
  (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)

include SP hR hf in
/-- A genuine average over all actual individually ordered edge Windows
above the SAME preassigned record. R=0 and empty catalogues are retained. -/
theorem native_fibre_eq_actual_edge_average (q:StarRecord B hc l beta) :
    starFibre B hc l beta h R j f q=
      (q.catalogue.card.factorial:ℝ≥0∞)⁻¹*
        ∑'s:RecordWindows B hc l beta q (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
          orderedRecordNN B hc h l beta q (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) R j f s := by
  rw [universal_actual_record_edge_factorial B hc h l beta q SP R hR j f hf,
    ←mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero q.catalogue.card)
      (by exact ENNReal.natCast_ne_top _),one_mul]

include hR hf in
/-- The literal ORIGINAL physical carrier NN integral sum is now an exact
actual-edge Window average with the universal proved-zero root cutoff.
It still sums canonical unlabelled records; the later global source
pattern/loop quotient is not asserted by this intermediate identity. -/
theorem original_physical_sum_actual_edge_averages :
    (∑'Y:CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y)=
      ∑'q:StarRecord B hc l beta,
        if legitimateRoot (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta)
          (rootCap R j) q.root then
          (q.catalogue.card.factorial:ℝ≥0∞)⁻¹*
            ∑'s:RecordWindows B hc l beta q (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
              orderedRecordNN B hc h l beta q (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) R j f s
        else 0 := by
  rw [physical_carrier_sum_uniform_root_cutoff B hc h l beta R hR j f hf SP]
  apply tsum_congr
  intro q
  by_cases hq:legitimateRoot (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta)
      (rootCap R j) q.root
  · rw [ite_eq_left hq,ite_eq_left hq]
    exact native_fibre_eq_actual_edge_average B hc h l beta SP R hR j f hf q
  · rw [ite_eq_right hq,ite_eq_right hq]

end WP.V5.WindowRecords
