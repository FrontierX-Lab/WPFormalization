import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPantsDecoration
import Papers.WP.Proof.Critical.ClusterOverdispersion

/-! One fixed *unoriented* primitive index for the entire random cluster measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.Probability WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.ActualOrientedPrimitive WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof

local instance clusterFree (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

abbrev OriginalClusterIndex := Classes.Primitive (sourceGroup 1)

def positiveClassOne : OriginalClusterIndex × Bool ≃ PositivePantsClass :=
  (twoSheetEquiv (sourceGroup 1)).trans ((primitiveClassEquiv 1).trans
    (Equiv.subtypeEquivRight (fun c => by
      rw [marked_active_iff, and_iff_right (one_ne_zero : (1 : ℝ≥0) ≠ 0)])))

instance originalClusterIndex_countable : Countable OriginalClusterIndex :=
  Function.Injective.countable (f := fun i => positiveClassOne (i, true)) (fun _ _ h =>
    congrArg Prod.fst (positiveClassOne.injective h))

def originalClusterLength (i : OriginalClusterIndex) (s : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (classLength (s : ℝ) (positiveClassOne (i, true)).val)

theorem original_cluster_length_continuous (i : OriginalClusterIndex) :
    Continuous (originalClusterLength i) :=
  continuous_real_toNNReal.comp
    (marked_length_continuous (classWord (positiveClassOne (i, true)).val))

private theorem reverse_same_period (s : ℝ≥0) (a : Primitive (sourceGroup 1)) :
    classLength (s : ℝ) (wordClass 1 (reverse (sourceGroup 1) a)) =
      classLength (s : ℝ) (wordClass 1 a) := by
  refine Quotient.inductionOn a ?_
  intro u
  change classLength (s : ℝ) (wordClass 1 (reverse _ (classOf _ u))) =
    classLength (s : ℝ) (wordClass 1 (classOf _ u))
  rw [reverse_classOf, wordClass_classOf, wordClass_classOf, reverseAxis_deck, map_inv]
  unfold classLength
  rw [wordLength_isConj _ (classWord_mk_isConj _), wordLength_isConj _ (classWord_mk_isConj _)]
  unfold wordLength Axial.Classification.traceLength wordMatrix
  rw [map_inv, Axial.Uniqueness.trace_inv]

theorem original_cluster_kernel_measure (s : ℝ≥0) (hs : 0 < s) :
    PoissonCluster.indexedKernelMeasure originalClusterLength s =
      originalTwoCuspMeasure ⟨s, hs⟩ := by
  classical
  have he (i : OriginalClusterIndex) (b : Bool) :
      Real.toNNReal (classLength (s : ℝ) (positiveClassOne (i, b)).val) =
        originalClusterLength i s := by
    let a := twoSheetEquiv (sourceGroup 1) (i, b)
    let d := twoSheetEquiv (sourceGroup 1) (i, true)
    have hf : forget (sourceGroup 1) a = forget (sourceGroup 1) d :=
      (forget_twoSheetEquiv _ _ _).trans (forget_twoSheetEquiv _ _ _).symm
    change Real.toNNReal (classLength (s : ℝ) (wordClass 1 a)) =
      Real.toNNReal (classLength (s : ℝ) (wordClass 1 d))
    rcases (forget_eq_iff _ a d).mp hf with h | h
    · rw [h]
    · rw [h, reverse_same_period]
  rw [(original_two_cusp_core_identification ⟨s, hs⟩).2.2.2]
  change _ = originalPantsSpectrum s
  have h2 := original_pants_spectrum_two_sheets s hs.ne'
  rw [← Measure.sum_comp_equiv positiveClassOne] at h2
  ext U hU
  have hh := congrArg (fun μ : Measure ℝ≥0 => μ U) h2
  rw [Measure.add_apply, Measure.sum_apply _ hU, ENNReal.tsum_prod'] at hh
  simp only [comp_apply, tsum_fintype, Fintype.sum_bool, he, ENNReal.tsum_add] at hh
  rw [PoissonCluster.indexedKernelMeasure, Measure.sum_apply _ hU]
  apply (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
  rw [two_mul, two_mul]
  exact hh.symm

end WP.V5.Spectral.SchulzeExact
