import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Cap
import Papers.WP.Proof.Local.ActualOrbitalCatalogueWP.Partition

/-! The literal fixed-type part of the original physical filling statistic,
and its exact reindexing by ordered physical cuts. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v u₀ v₀ w₀
namespace WP.V5.Spectral.TypedCarrier

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.OrbitalPartition
open WP.V5.WindowRecords WP.V5.RootedWindows WP.V5.OrbitalWindow
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u₀, v₀} Psi}
  {H : HyperbolicCurveGeometry.{u₀, v₀, w₀} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W : ClassicalWPSource SB)
  (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = Set.univ) (hB : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)

open scoped _root_.Classical in
private abbrev actualRecordPiece (q : StarRecord B hc l beta) :=
  recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root

open scoped _root_.Classical in
/-- The original normalized carrier type, including one stable exterior
component of the same actual cut. The two sides of a self-glued cuff are
counted in the carrier boundary count. -/
def originalCarrierRecordMatches (q : StarRecord B hc l beta) (h a k : ℕ) : Prop :=
  let C := actualRecordPiece B hc l beta q
  1 < (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).components ∧
    C.model.genus = h ∧ C.model.cusps = a ∧ C.model.boundaries = k

open scoped _root_.Classical in
private def recordFillingOrbital (q : StarRecord B hc l beta) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  let C := actualRecordPiece B hc l beta q
  ∑ α ∈ (C.model.curves.short T).filter (FullFilling C.model C.boundary),
    ∑ ν ∈ Finset.Icc 1 ⌊T / C.model.curves.length α⌋₊,
      C.model.curves.length α * f ((ν : ℝ) * C.model.curves.length α) /
        Real.sinh ((ν : ℝ) * C.model.curves.length α / 2)

open scoped _root_.Classical in
/-- The literal nonnegative true fixed-type carrier orbital count. -/
def originalTypedCarrierOrbitalNN (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ∑' q : StarRecord B hc l beta,
    if originalCarrierRecordMatches B hc l beta q h a k then
      ENNReal.ofReal (recordFillingOrbital B hc l beta q f T) else 0

open scoped _root_.Classical in
/-- Signed original fixed-type orbital sum on the actual physical carriers. -/
def originalTypedCarrierOrbital (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑' q : StarRecord B hc l beta,
    if originalCarrierRecordMatches B hc l beta q h a k then
      recordFillingOrbital B hc l beta q f T else 0

set_option maxHeartbeats 0 in
-- The proof elaborates the finite support of the original ordered record partition.
open scoped _root_.Classical in
include W hB in
private theorem typed_record_summable (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ) :
    Summable (fun q : StarRecord B hc l beta =>
      if originalCarrierRecordMatches B hc l beta q h a k then
        recordFillingOrbital B hc l beta q f T else 0) := by
  obtain ⟨_SP, _c, record, _, _, hPartition⟩ :=
    WP.V5.CutFillingPrimitive.exists_nonsimple_record_partition W B hc hB l beta
  let S := ((B.curves.short T).subtype (fun g => ¬SimpleTrace B g)).image record
  apply summable_of_hasFiniteSupport
  apply (Finset.finite_toSet S).subset
  intro q hq
  by_contra hnot
  have hZero : recordFillingOrbital B hc l beta q f T = 0 := (hPartition T f).2 q hnot
  exact hq (by simp [hZero])

open scoped _root_.Classical in
theorem original_typed_carrier_orbital_nonnegative (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ originalTypedCarrierOrbital B hc l beta h a k f T := by
  unfold originalTypedCarrierOrbital
  apply tsum_nonneg
  intro q
  split
  · exact WP.V5.OrbitalOrderedNN.literal_orbital_nonnegative _ _ f T hf
  · exact le_rfl

set_option maxHeartbeats 0 in
-- The signed orbital terms are compared on the original finite support.
open scoped _root_.Classical in
include W hB in
/-- The nonnegative original measure is the genuine real fixed-type
sum in the positive-test case. -/
theorem original_typed_carrier_orbital_ofReal (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (originalTypedCarrierOrbital B hc l beta h a k f T) =
      originalTypedCarrierOrbitalNN B hc l beta h a k f T := by
  unfold originalTypedCarrierOrbital originalTypedCarrierOrbitalNN
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun q => by
      split
      · exact WP.V5.OrbitalOrderedNN.literal_orbital_nonnegative _ _ f T hf
      · exact le_rfl)
    (typed_record_summable W B hc hB l beta h a k f T)]
  apply tsum_congr
  intro q
  split_ifs <;> simp

set_option maxHeartbeats 0 in
-- The subtraction unfolds the weights on the same original carriers.
open scoped _root_.Classical in
include W hB in
/-- Exact fixed-type orbital linearity in the signed test. -/
theorem original_typed_carrier_orbital_sub (h a k : ℕ) (f q : ℝ → ℝ) (T : ℝ) :
    originalTypedCarrierOrbital B hc l beta h a k (fun x => f x - q x) T =
      originalTypedCarrierOrbital B hc l beta h a k f T -
      originalTypedCarrierOrbital B hc l beta h a k q T := by
  unfold originalTypedCarrierOrbital
  rw [← (typed_record_summable W B hc hB l beta h a k f T).tsum_sub
    (typed_record_summable W B hc hB l beta h a k q T)]
  apply tsum_congr
  intro Q
  split_ifs with hmatch
  · unfold recordFillingOrbital
    simp only [Finset.sum_sub_distrib, mul_sub, sub_div]
  · exact (sub_zero _).symm

set_option maxHeartbeats 0 in
-- The proof reindexes the physical records and the finite ordered windows.
open scoped _root_.Classical in
include W hB in
/-- The fixed-type original physical count uses exactly r! orderings of its
true ambient cuffs, even when carrier slots share the same cuff. The
finite rank cap follows from the original filling-area inequality. -/
theorem original_typed_carrier_eq_finite_ordered (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (L : ℕ) (hL : ⌊2 * T / Real.pi⌋₊ + 2 ≤ L) :
    originalTypedCarrierOrbitalNN B hc l beta h a k f T =
    ∑ r ∈ Finset.range (L + 1), (r.factorial : ℝ≥0∞)⁻¹ *
      ∑' s : OrderedRoot B hc l beta r (2 * T),
        if originalCarrierRecordMatches B hc l beta (canonicalRecord B hc l beta s) h a k then
          ENNReal.ofReal (let C := piece B hc l beta s.1 s.2.val
            ∑ α ∈ (C.model.curves.short T).filter (FullFilling C.model C.boundary),
              ∑ ν ∈ Finset.Icc 1 ⌊T / C.model.curves.length α⌋₊,
                C.model.curves.length α * f ((ν : ℝ) * C.model.curves.length α) /
                  Real.sinh ((ν : ℝ) * C.model.curves.length α / 2)) else 0 := by
  classical
  let S := Finset.range (L + 1)
  let w (q : StarRecord B hc l beta) : ℝ≥0∞ :=
    if originalCarrierRecordMatches B hc l beta q h a k then
      ENNReal.ofReal (recordFillingOrbital B hc l beta q f T) else 0
  have hZero (q : StarRecord B hc l beta)
      (hq : recordFillingOrbital B hc l beta q f T = 0) : w q = 0 :=
    by simp [w, hq]
  have hCap (q : StarRecord B hc l beta) (hq : w q ≠ 0) :
      q.catalogue.card ∈ S :=
    Finset.mem_range.mpr (by
      have hh := WP.V5.OrbitalOrderedNN.nonzero_record_edge_count W B hc hB l beta q f T
        (fun he => hq (hZero q he))
      omega)
  have hShort (q : StarRecord B hc l beta) (hq : w q ≠ 0) :
      q.catalogue ⊆ B.curves.short (2 * T) := by
    obtain ⟨_, hh⟩ :=
      WP.V5.FillingCarrierRecord.exists_actual_orbital_carrier_record W B hc hB l beta
    exact (hh q f T (fun he => hq (hZero q he))).2
  have hEach (r : ℕ) :
      ((r.factorial : ℝ≥0∞)⁻¹ * ∑' s : OrderedRoot B hc l beta r (2 * T),
        w (canonicalRecord B hc l beta s)) =
      ∑' q : StarRecord B hc l beta, if q.catalogue.card = r then w q else 0 := by
    have hw : (∑' s : OrderedRoot B hc l beta r (2 * T), w (canonicalRecord B hc l beta s)) =
      (r.factorial : ℝ≥0∞) *
        ∑' q : StarRecord B hc l beta, if q.catalogue.card = r then w q else 0 := by
      rw [WP.V5.OrbitalOrderedNN.weighted_ordered_reindex B hc l beta r (2 * T) w,
        ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro q
      by_cases hq : w q = 0
      · simp [hq]
      · simp only [hShort q hq, and_true]
        split <;> simp [*]
    rw [hw, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero r)
      (by exact ENNReal.natCast_ne_top _), one_mul]
  change (∑' q, w q) = _
  calc
    _ = ∑' q, ∑ r ∈ S, if q.catalogue.card = r then w q else 0 := by
      apply tsum_congr
      intro q
      by_cases hq : w q = 0
      · simp [hq]
      · rw [Finset.sum_eq_single_of_mem q.catalogue.card (hCap q hq)]
        · exact (ite_eq_left rfl).symm
        · intro r _ hr
          exact ite_eq_right (Ne.symm hr)
    _ = ∑ r ∈ S, ∑' q, if q.catalogue.card = r then w q else 0 :=
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← hEach]
      congr 1
      apply tsum_congr
      intro s
      unfold w
      split
      · exact (WP.V5.OrbitalOrderedNN.ordered_orbital_eq_canonical_record B hc l beta r
          (2 * T) s f T).symm
      · rfl

end WP.V5.Spectral.TypedCarrier
