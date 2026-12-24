import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! A finite deterministic control measure for the almost-sure null sets of
an arbitrary random locally finite point measure. No moment assumption is used. -/
noncomputable section
namespace WP.Probability
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- The local mass is normalized before averaging, so an infinite first
moment causes no difficulty. -/
def normalizedPointMeasureRestriction (K : Set E) (ξ : PointMeasure E) : Measure E :=
  (ξ.toMeasure K + 1)⁻¹ • ξ.toMeasure.restrict K

lemma normalizedPointMeasureRestriction_measurable {K : Set E} (hK : MeasurableSet K) :
    Measurable (normalizedPointMeasureRestriction K) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [normalizedPointMeasureRestriction, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hs]
  exact ((pointMeasure_borel_eval_measurable hK).add_const 1).inv.mul
    (pointMeasure_borel_eval_measurable (hs.inter hK))

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma normalizedPointMeasureRestriction_univ_le (K : Set E) (ξ : PointMeasure E) :
    normalizedPointMeasureRestriction K ξ univ ≤ 1 := by
  simp only [normalizedPointMeasureRestriction, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ]
  exact (mul_le_mul_right (le_add_right le_rfl) _).trans (ENNReal.inv_mul_le_one _)

def localPointMeasureControl (Q : ProbabilityMeasure (PointMeasure E)) (K : Set E) : Measure E :=
  (Q : Measure (PointMeasure E)).bind (normalizedPointMeasureRestriction K)

lemma localPointMeasureControl_univ_le (Q : ProbabilityMeasure (PointMeasure E))
    {K : Set E} (hK : MeasurableSet K) : localPointMeasureControl Q K univ ≤ 1 := by
  rw [localPointMeasureControl, Measure.bind_apply MeasurableSet.univ
    (normalizedPointMeasureRestriction_measurable hK).aemeasurable]
  calc
    _ ≤ ∫⁻ _ : PointMeasure E, 1 ∂(Q : Measure (PointMeasure E)) :=
      lintegral_mono (normalizedPointMeasureRestriction_univ_le K)
    _ = 1 := by simp

lemma localPointMeasureControl_null_iff (Q : ProbabilityMeasure (PointMeasure E))
    {K : Set E} (hK : IsCompact K) {s : Set E} (hs : MeasurableSet s) :
    localPointMeasureControl Q K s = 0 ↔
      ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure (s ∩ K) = 0 := by
  have hm : Measurable (fun ξ : PointMeasure E => normalizedPointMeasureRestriction K ξ s) :=
    (Measure.measurable_coe hs).comp
      (normalizedPointMeasureRestriction_measurable hK.isClosed.measurableSet)
  rw [localPointMeasureControl, Measure.bind_apply hs
    (normalizedPointMeasureRestriction_measurable hK.isClosed.measurableSet).aemeasurable,
    lintegral_eq_zero_iff hm]
  apply eventually_congr
  apply Eventually.of_forall
  intro ξ
  simp only [normalizedPointMeasureRestriction, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, Pi.zero_apply]
  have hfinite : ξ.toMeasure K + 1 ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨hK.measure_lt_top.ne, ENNReal.one_ne_top⟩
  rw [mul_eq_zero]
  simp [ENNReal.inv_ne_zero.mpr hfinite]

/-- Geometric averaging of the bounded local averages over a compact exhaustion. -/
def pointMeasureControlMeasure (Q : ProbabilityMeasure (PointMeasure E))
    (K : CompactExhaustion E) : Measure E :=
  Measure.sum (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n • localPointMeasureControl Q (K n))

instance pointMeasureControlMeasure_finite (Q : ProbabilityMeasure (PointMeasure E))
    (K : CompactExhaustion E) : IsFiniteMeasure (pointMeasureControlMeasure Q K) := by
  constructor
  rw [pointMeasureControlMeasure, Measure.sum_apply _ MeasurableSet.univ]
  calc
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
      apply ENNReal.tsum_le_tsum
      intro n
      simpa only [Measure.smul_apply, smul_eq_mul, mul_one] using
        mul_le_mul_right (localPointMeasureControl_univ_le Q (K.isCompact n).isClosed.measurableSet)
          ((2⁻¹ : ℝ≥0∞) ^ n)
    _ < ∞ := by rw [ENNReal.tsum_geometric_two]; simp

lemma pointMeasureControlMeasure_null_iff (Q : ProbabilityMeasure (PointMeasure E))
    (K : CompactExhaustion E) {s : Set E} (hs : MeasurableSet s) :
    pointMeasureControlMeasure Q K s = 0 ↔
      ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure s = 0 := by
  have hw (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 :=
    pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num))
  rw [pointMeasureControlMeasure, Measure.sum_apply _ hs, ENNReal.tsum_eq_zero]
  simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero, hw, false_or,
    localPointMeasureControl_null_iff Q (K.isCompact _) hs]
  rw [← ae_all_iff]
  apply eventually_congr
  apply Eventually.of_forall
  intro ξ
  constructor
  · intro hnull
    have heq : s = ⋃ n : ℕ, s ∩ K n := by
      rw [← inter_iUnion, K.iUnion_eq, inter_univ]
    rw [heq]
    exact measure_iUnion_null hnull
  · intro hnull n
    exact measure_mono_null inter_subset_left hnull

/-- Every random locally finite point measure admits a finite Radon control
measure with exactly its almost-sure Borel null sets. -/
theorem exists_finitePointMeasureControl (Q : ProbabilityMeasure (PointMeasure E)) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧ Measure.Regular ν ∧
      ∀ s : Set E, MeasurableSet s →
        (ν s = 0 ↔ ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure s = 0) := by
  let K := CompactExhaustion.choice E
  exact ⟨pointMeasureControlMeasure Q K, inferInstance, inferInstance,
    fun _ hs => pointMeasureControlMeasure_null_iff Q K hs⟩

end WP.Probability
