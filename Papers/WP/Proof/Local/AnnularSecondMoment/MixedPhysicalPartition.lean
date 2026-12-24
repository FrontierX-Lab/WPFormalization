import Papers.WP.Proof.Local.AnnularSecondMoment.MixedInteriorWaist

/-! The original full two-root mixed product differs from its physical
leading exterior stratum only by the three verified geometric remainders. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.SupportConjugation WP.V5.AnnularMean
open WP.V5.BoundedCodes WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.OuterSigned
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.NonannularPairPartition
open WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- Each physical pair from the original simple-waist list and carrier
with its boundary catalogue is counted once in the leading exterior cut. -/
def physicalMixedLeadingExteriorSumAtBoundary
    (boundary : CarrierImage B hc SP → Finset B.curves.Primitive) (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
  ∑' Y : CarrierImage B hc SP, physicalCarrierFibre B hc h SP R j f Y *
    ∑ γ ∈ actualSimpleFamily B L,
      if Disjoint (B.curves.trace γ) Y.val ∧ γ ∉ boundary Y ∧
        isLeadingPhysicalExteriorPairAtBoundary B hc l beta SP W Y (boundary Y) γ
      then q (B.curves.length γ) else 0

/-- The leading exterior sum with the original matching boundary catalogue
for every physical carrier. -/
def physicalMixedLeadingExteriorSum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  physicalMixedLeadingExteriorSumAtBoundary B hc h l beta SP
    (fun Y => boundaryCatalogue B (normalizedPiece B hc l SP Y)) R L j f q

private theorem physical_exterior_nonleading_eq_simple_sum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) :
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    physicalExteriorNonleadingSum B hc h l beta SP R L j f q =
      ∑' Y : CarrierImage B hc SP, physicalCarrierFibre B hc h SP R j f Y *
        ∑ γ ∈ actualSimpleFamily B L,
          if Disjoint (B.curves.trace γ) Y.val ∧
            γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y) ∧
            ¬isLeadingPhysicalExteriorPair B hc l beta SP W Y γ
          then q (B.curves.length γ) else 0 := by
  intro W
  let U := nonleadingPhysicalExteriorPairs B hc h l beta SP R L j f
  let value (p : CarrierImage B hc SP × B.curves.Primitive) :=
    physicalCarrierFibre B hc h SP R j f p.1 * q (B.curves.length p.2)
  change (∑' a : U, value a.val) = _
  rw [tsum_subtype U value,ENNReal.tsum_prod']
  apply tsum_congr
  intro Y
  rw [tsum_eq_sum (s:=actualSimpleFamily B L),Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro γ hγ
    obtain ⟨hL,hS⟩ := (mem_actualSimpleFamily B L γ).mp hγ
    by_cases hz : physicalCarrierFibre B hc h SP R j f Y = 0
    · have hp : (Y,γ) ∉ U := fun ht => ht.2.2.2.2.1 hz
      rw [indicator_of_notMem hp,hz,zero_mul]
    · by_cases hs : Disjoint (B.curves.trace γ) Y.val ∧
          γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y) ∧
          ¬isLeadingPhysicalExteriorPair B hc l beta SP W Y γ
      · have hp : (Y,γ) ∈ nonleadingPhysicalExteriorPairs B hc h l beta SP R L j f :=
          ⟨hS,hL,hs.1,hs.2.1,hz,hs.2.2⟩
        rw [indicator_of_mem hp,ite_eq_left hs]
      · have hp : (Y,γ) ∉ nonleadingPhysicalExteriorPairs B hc h l beta SP R L j f :=
          fun ht => hs ⟨ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.2⟩
        rw [indicator_of_notMem hp,ite_eq_right hs,mul_zero]
  · intro γ hγ
    have hp : (Y,γ) ∉ nonleadingPhysicalExteriorPairs B hc h l beta SP R L j f :=
      fun ht => hγ ((mem_actualSimpleFamily B L γ).mpr ⟨ht.2.1,ht.1⟩)
    exact indicator_of_notMem hp _

/-- The leading weight is a submass of the full physical two-root product.
The full product is at most the leading weight plus the three actual
remainders: outside nonleading edges, coincident waists, interior overlaps. -/
theorem physical_mixed_leading_squeeze (R L : ℝ) (j : ℕ) (hj : 0 < j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) :
    let P := sourceNN B hc h R j f * actualSimpleSum B L q
    let N := physicalMixedLeadingExteriorSum B hc h l beta SP R L j f q
    N ≤ P ∧ P ≤ N + physicalExteriorNonleadingSum B hc h l beta SP R L j f q +
      physicalMixedBoundaryWaistSum B hc h l SP R L j f q +
      physicalMixedInteriorWaistSum B hc h SP R L j f q := by
  dsimp only
  rw [actual_sourceNN_eq_physical_carrier_sum B hc h SP R j hj f hf,
    ← ENNReal.tsum_mul_right,physical_exterior_nonleading_eq_simple_sum B hc h l beta SP]
  unfold physicalMixedLeadingExteriorSum physicalMixedLeadingExteriorSumAtBoundary
    physicalMixedBoundaryWaistSum physicalMixedInteriorWaistSum
  dsimp only
  constructor
  · apply ENNReal.tsum_le_tsum
    intro Y
    apply mul_le_mul' le_rfl
    apply Finset.sum_le_sum
    intro γ _
    split_ifs
    · exact le_rfl
    · exact bot_le
  · simp only [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro Y
    simp only [← mul_add]
    apply mul_le_mul' le_rfl
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    let E := actualSimpleFamily B L
    let bd := boundaryCatalogue B (normalizedPiece B hc l SP Y)
    let I (γ : B.curves.Primitive) := ¬Disjoint (B.curves.trace γ) Y.val
    let w (γ : B.curves.Primitive) := q (B.curves.length γ)
    have hI : interiorWaists B hc SP L Y = E.filter I := by
      ext γ
      simp only [interiorWaists,E,actualSimpleFamily,Finset.mem_filter,I]
      tauto
    unfold actualSimpleSum
    rw [hI,Finset.sum_filter]
    have hB : (∑ γ ∈ E, if γ ∈ bd then w γ else 0) ≤
        ∑ γ ∈ bd, if B.curves.length γ ≤ L then w γ else 0 := by
      rw [← Finset.sum_filter]
      calc
        _ = ∑ γ ∈ E.filter (fun γ => γ ∈ bd), if B.curves.length γ ≤ L then w γ else 0 := by
          apply Finset.sum_congr rfl
          intro γ hγ
          have hL := ((mem_actualSimpleFamily B L γ).mp (Finset.mem_filter.mp hγ).1).1
          rw [ite_eq_left hL]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => (Finset.mem_filter.mp hγ).2)
          (fun _ _ _ => bot_le)
    refine le_trans ?_ (add_le_add_left (add_le_add_right hB _) _)
    change (∑ γ ∈ E, w γ) ≤
      (((∑ γ ∈ E, if Disjoint (B.curves.trace γ) Y.val ∧ γ ∉ bd ∧
            isLeadingPhysicalExteriorPair B hc l beta SP W Y γ then w γ else 0) +
        (∑ γ ∈ E, if Disjoint (B.curves.trace γ) Y.val ∧ γ ∉ bd ∧
            ¬isLeadingPhysicalExteriorPair B hc l beta SP W Y γ then w γ else 0)) +
        (∑ γ ∈ E, if γ ∈ bd then w γ else 0)) +
        (∑ γ ∈ E, if I γ then w γ else 0)
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro γ _
    by_cases hd : Disjoint (B.curves.trace γ) Y.val
    · by_cases hb : γ ∈ bd
      · simp [hd,hb,bd,I,w]
      · by_cases hl : isLeadingPhysicalExteriorPair B hc l beta SP W Y γ <;>
          simp [hd,hb,hl,bd,I,w,W]
    · simp [hd,bd,I,w]

end WP.V5.Stage1.MixedCarrierWaist
