import Papers.WP.Proof.RandomGeometry.V5BCNative.CutrootComparison.ColorPartition

/-! Own native degree-measure comparison. Only the actual arbitrary-side
root versus cut-root choice changes; no scalar PMF or BC tail input is
postulated. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CutRootComparison
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot RedSlots

theorem measure_red_degree_le_two_black (μ : Measure RootBlobSeed)
    (hmap : μ.map successorRootBlob = μ) (K : ℕ) :
    μ (redDegreeSet K) ≤ 2 * μ (blackRootRedSet K) := by
  by_cases hK : K=0
  · subst K
    rw [redDegreeSet_zero,measure_empty]
    exact zero_le
  · rw [measure_red_degree μ hmap,measure_black_root_red μ hmap,← mul_assoc]
    have hc : ((K+1 : ℕ) : ℝ≥0∞) ≤ 2 * (K : ℝ≥0∞) := by
      exact_mod_cast (show K+1 ≤ 2*K by omega)
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem measure_degree_le_two_cutRoot (μ : Measure RootBlobSeed)
    (hmap : μ.map successorRootBlob = μ) (K : ℕ) :
    μ (degreeSet K) ≤ 2 * μ (cutRootDegreeSet K) := by
  rw [degreeSet_color_union,cutRootDegreeSet_color_union,
    measure_union (noRed_red_disjoint K) (measurableSet_redDegreeSet K),
    measure_union (noRed_blackRed_disjoint K) (measurableSet_blackRootRedSet K),mul_add]
  apply add_le_add
  · calc
      _ = 1 * μ (noRedDegreeSet K) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by positivity)
  · exact measure_red_degree_le_two_black μ hmap K

def cutRootMeasure : Measure RootBlobSeed := rootPatchMeasure.restrict cutRootSeedSet

def nativeDegreeMeasure : Measure ℕ := rootPatchMeasure.map (fun d => blackPorts d.1)
def cutRootDegreeMeasure : Measure ℕ := cutRootMeasure.map (fun d => blackPorts d.1)

theorem measurable_blackPortsSeed : Measurable (fun d : RootBlobSeed => blackPorts d.1) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape => blackPorts p)
  exact measurable_const

theorem nativeDegreeMeasure_atom (K : ℕ) :
    nativeDegreeMeasure {K} = rootPatchMeasure (degreeSet K) := by
  rw [nativeDegreeMeasure,Measure.map_apply measurable_blackPortsSeed (measurableSet_singleton K)]
  rfl

theorem cutRootDegreeMeasure_atom (K : ℕ) :
    cutRootDegreeMeasure {K} = rootPatchMeasure (cutRootDegreeSet K) := by
  rw [cutRootDegreeMeasure,Measure.map_apply measurable_blackPortsSeed (measurableSet_singleton K)]
  change (rootPatchMeasure.restrict cutRootSeedSet) (degreeSet K) = _
  rw [Measure.restrict_apply (measurableSet_degreeSet K)]
  rfl

theorem nat_measure_le_of_singleton (μ ν : Measure ℕ) (h : ∀ K, μ {K} ≤ ν {K}) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro S hS
  calc
    _ = (Measure.sum (fun K => μ {K} • Measure.dirac K)) S :=
      (congrArg (fun τ : Measure ℕ => τ S) (Measure.sum_smul_dirac μ)).symm
    _ = ∑' K, μ {K} * (Measure.dirac K) S := by
      rw [Measure.sum_apply _ hS]
      simp only [Measure.smul_apply,smul_eq_mul]
    _ ≤ ∑' K, ν {K} * (Measure.dirac K) S :=
      ENNReal.tsum_le_tsum (fun K => mul_le_mul_of_nonneg_right (h K) (by positivity))
    _ = (Measure.sum (fun K => ν {K} • Measure.dirac K)) S := by
      rw [Measure.sum_apply _ hS]
      simp only [Measure.smul_apply,smul_eq_mul]
    _ = _ := congrArg (fun τ : Measure ℕ => τ S) (Measure.sum_smul_dirac ν)

theorem actual_native_degree_le_two_cutRoot :
    nativeDegreeMeasure ≤ (2 : ℝ≥0∞) • cutRootDegreeMeasure := by
  apply nat_measure_le_of_singleton
  intro K
  rw [Measure.smul_apply,smul_eq_mul,nativeDegreeMeasure_atom,cutRootDegreeMeasure_atom]
  exact measure_degree_le_two_cutRoot rootPatchMeasure successorRootBlob_rootPatch_map K

theorem nativeDegreeMeasure_total : nativeDegreeMeasure univ = rootPatchMeasure univ := by
  rw [nativeDegreeMeasure,Measure.map_apply measurable_blackPortsSeed MeasurableSet.univ,preimage_univ]

theorem cutRootDegreeMeasure_total : cutRootDegreeMeasure univ = cutRootMeasure univ := by
  rw [cutRootDegreeMeasure,Measure.map_apply measurable_blackPortsSeed MeasurableSet.univ,preimage_univ]

theorem actual_native_raw_total_le_two_cutRoot : rootPatchMeasure univ ≤ 2 * cutRootMeasure univ := by
  have h := Measure.le_iff.mp actual_native_degree_le_two_cutRoot univ MeasurableSet.univ
  simpa only [Measure.smul_apply,smul_eq_mul,nativeDegreeMeasure_total,cutRootDegreeMeasure_total] using h

theorem actual_native_raw_finite_of_cutRoot (h : cutRootMeasure univ ≠ ∞) :
    rootPatchMeasure univ ≠ ∞ := by
  apply ne_top_of_le_ne_top _ actual_native_raw_total_le_two_cutRoot
  exact ENNReal.mul_ne_top (by simp) h

end WP.V5.Brownian.BC.CutRootComparison
