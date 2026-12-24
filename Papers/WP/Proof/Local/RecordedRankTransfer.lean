import Papers.WP.Proof.Local.RecordedRerootUniform
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCuspRankUniform
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedChildPlanarHeightApproximation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRecordedChildRootProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideFirstMarginal

/-! Compare arbitrary events by the injective inclusion of the planar
nonroot leaf ranks of the recorded child in the physical forest cycle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry

theorem cycle_probability (N : ℕ) : IsProbabilityMeasure (uniformForestCycle N) := by
  constructor
  rw [uniformForestCycle,Measure.smul_apply,Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,ENat.toENNReal_coe,smul_eq_mul]
  have h0 : (((N + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by positivity
  simpa only [Nat.cast_add,Nat.cast_one] using
    ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top (N + 1))

def retainedFraction (N A : ℕ) : ℝ≥0∞ :=
  (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ * ((N + 1 - A : ℕ) : ℝ≥0∞)

private theorem rank_count (N A m : ℕ) (hm : 2 ≤ m) (hA : N + 1 - A ≤ m)
    (f : Fin m → Fin (N + 1)) (hf : Function.Injective f) (X : Set I) (Y : Set (Fin (N + 1)))
    (h : ∀ u ∈ X, ∀ i : Fin m, |(u : ℝ) - (i.val : ℝ) / m| ≤ (m : ℝ)⁻¹ → f i ∈ Y) :
    retainedFraction N A * volume X ≤ uniformForestCycle N Y := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2,by omega⟩
  let S := f ⁻¹' Y
  have hs : MeasurableSet S := S.to_countable.measurableSet
  have hb : X ⊆ originalFullCuspRank k ⁻¹' S := by
    intro u hu
    apply h u hu
    rw [abs_sub_comm,← one_div]
    exact originalFullCuspRank_time_error k u
  have hp := measure_mono (μ := volume) hb
  rw [← Measure.map_apply (measurable_originalFullCuspRank k) hs,
    originalFullCuspRank_map_uniform,Measure.smul_apply,smul_eq_mul] at hp
  have hc : Measure.count S ≤ Measure.count Y := by
    have he : Measure.count S = Measure.count (f '' S) := by
      rw [Measure.count_apply hs,Measure.count_apply (f '' S).to_countable.measurableSet,
        hf.encard_image]
    exact he.trans_le (measure_mono (image_preimage_subset f Y))
  have hb' : ((N + 1 - A : ℕ) : ℝ≥0∞) * volume X ≤ Measure.count Y := calc
    _ ≤ ((k + 2 : ℕ) : ℝ≥0∞) * (((k + 2 : ℕ) : ℝ≥0∞)⁻¹ * Measure.count S) := by
      exact mul_le_mul' (by exact_mod_cast hA) hp
    _ = Measure.count S := by
      rw [← mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]
    _ ≤ _ := hc
  rw [retainedFraction,mul_assoc,uniformForestCycle,Measure.smul_apply,smul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_right hb' _

def retainedRank {N : ℕ} (d : FiniteForestSeed) (hN : forestLeafCount d = N + 1)
    (p : BlackPort d.1) (i : Fin (d.2.2 p).1.numLeaves) : Fin (N + 1) :=
  (finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size d))).symm
    (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p)
      ((leafNodeOrder (d.2.2 p).1).symm i))).val

theorem retainedRank_injective {N : ℕ} (d : FiniteForestSeed) (hN : forestLeafCount d = N + 1)
    (p : BlackPort d.1) : Function.Injective (retainedRank d hN p) := by
  intro i j hij
  exact (leafNodeOrder (d.2.2 p).1).symm.injective
    ((actualChildPlanarLeafEquiv (d.2.2 p)).injective ((forestChildPhysicalRankEquiv d p).injective
      (Subtype.ext ((finCongr (hN.symm.trans
        (forestLeafCount_eq_fullForestTree_size d))).symm.injective hij))))

/-- For each forest the loss of mass is at most the relative number
of discarded leaves, without assuming the retained port independent. -/
theorem retained_rank_lower (N A : ℕ) (d : FiniteForestSeed) (hN : forestLeafCount d = N + 1)
    (p : BlackPort d.1) (C : CompleteDecoration)
    (hC : jointCode (N + 1) d = Sum.inr (C, d.2.2 p))
    (hBig : (N + 1) / 2 < (d.2.2 p).1.numLeaves)
    (hm : 2 ≤ (d.2.2 p).1.numLeaves) (hA : completeSideMass C ≤ A)
    (hCells : ForestCellSupport d)
    (hRight : ∀ j : Fin (N + 1), noRightCubicAngles (forestRerootTree d j.val))
    (X : Set I) (Y : Set C(I, ℝ))
    (h : ∀ u ∈ X, ∀ i : LeafNodeIndex (d.2.2 p).1,
      |(u : ℝ) - ((leafNodeOrder (d.2.2 p).1 i).val : ℝ) / (d.2.2 p).1.numLeaves| ≤
        ((d.2.2 p).1.numLeaves : ℝ)⁻¹ →
      ∀ y : C(I, ℝ),
        dist y (finiteNormalizedContourHeight
          (physicalLeafReroot (d.2.2 p) ((leafNodeOrder (d.2.2 p).1 i).val + 1))) ≤
          (8 * (A : ℝ) + 4) / Real.sqrt ((N : ℝ) + 1) → y ∈ Y) :
    retainedFraction N A * volume X ≤ uniformForestCycle N
      {j | finiteNormalizedContourHeight (forestRerootTree d j.val) ∈ Y} := by
  have hSize := (actual_recorded_child_size _ d hN C _ hC).1
  apply rank_count N A _ hm (by omega) (retainedRank d hN p) (retainedRank_injective d hN p)
  intro u hu j hj
  let i := (leafNodeOrder (d.2.2 p).1).symm j
  have hi : leafNodeOrder (d.2.2 p).1 i = j := Equiv.apply_symm_apply _ _
  have hr := actual_retained_child_planar_height_bound N d hN p C hC hBig i hCells
    (hRight (retainedRank d hN p j))
  apply h u hu i (by rw [hi]; exact hj)
  refine le_trans hr ?_
  have hle : completeSideMass C - 1 ≤ A := by omega
  gcongr

end WP.V5.Brownian.BC.FiniteForestCoding
