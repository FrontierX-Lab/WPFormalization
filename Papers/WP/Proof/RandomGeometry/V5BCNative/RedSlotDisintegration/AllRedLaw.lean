import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlotDisintegration.Sectors

/-! Canonical incoming-red angular cell times an independent uniformly
chosen real red slot gives the COMPLETE native all-red angular measure.
This is a proved forward measure dictionary, without a cycle-period field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RedSlotDisintegration
open Common VertexRoot CyclicReroot RedSlots MeasureTheory Set
open scoped ENNReal

instance incomingRedAngular_sFinite (K : ℕ) : SFinite (incomingRedAngular K) := by
  unfold incomingRedAngular rootPatchMeasure patchCellMeasure angleVolume
  infer_instance

def uniformSlot (K : ℕ) : Measure (Fin (K+1)) := ((K+1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformSlot_probability (K : ℕ) : IsProbabilityMeasure (uniformSlot K) := by
  constructor
  rw [uniformSlot,Measure.smul_apply,Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,ENat.toENNReal_coe,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.succ_ne_zero K) (by finiteness)

def rerootAtSlot (K : ℕ) (q : RootBlobSeed × Fin (K+1)) : RootBlobSeed :=
  predecessorRootBlob^[q.2.val] q.1

theorem measurable_rerootAtSlot (K : ℕ) : Measurable (rerootAtSlot K) :=
  measurable_from_prod_countable_left (fun i : Fin (K+1) => measurable_predecessorRootBlob.iterate i.val)

/-- The independent slot has its actual uniform probability, while the
canonical angular factor retains its original raw mass and every angle. -/
def authorRedAngular (K : ℕ) : Measure RootBlobSeed :=
  ((incomingRedAngular K).prod (uniformSlot K)).map (rerootAtSlot K)

theorem actual_canonical_red_slot_product (K : ℕ) :
    authorRedAngular K=((K+1 : ℕ) : ℝ≥0∞)⁻¹ • rootPatchMeasure.restrict (redDegreeSet K) := by
  rw [authorRedAngular,uniformSlot,Measure.prod_smul_right,
    Measure.map_smul _ (measurable_rerootAtSlot K).aemeasurable]
  congr 1
  rw [Measure.count,Measure.prod_sum_right,Measure.map_sum (measurable_rerootAtSlot K).aemeasurable,
    actual_all_red_angular_sum K]
  apply congrArg Measure.sum
  funext i
  rw [Measure.prod_dirac,Measure.map_map (measurable_rerootAtSlot K)
    (show Measurable (fun d : RootBlobSeed => (d,i)) from measurable_id.prodMk measurable_const)]
  rfl

/-- The published redbranch coefficient's K+1 slots, now at FULL-measure
level. K=1 retains both real red positions. No physical/q law is assumed. -/
theorem actual_unweighted_red_slots (K : ℕ) :
    ((K+1 : ℕ) : ℝ≥0∞) • authorRedAngular K=rootPatchMeasure.restrict (redDegreeSet K) := by
  rw [actual_canonical_red_slot_product,smul_smul,
    ENNReal.mul_inv_cancel (by exact_mod_cast Nat.succ_ne_zero K) (by finiteness),one_smul]

end WP.V5.Brownian.BC.RedSlotDisintegration
