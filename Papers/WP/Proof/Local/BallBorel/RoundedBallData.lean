import Papers.WP.Proof.Geometry.V5MeasuredTopologies
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Discrete codes for finite labelled measured metric spaces. Distances use
upward rounding with positive separation of distinct labels. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Local.BallBorel

open WP.V5.MeasuredGeometry

/-- The integer distance matrices of metrics on the same finite label set. -/
def FiniteDistanceMatrix (n : ℕ) :=
  {d : Fin n → Fin n → ℕ //
    (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧
    (∀ i j k, d i k ≤ d i j + d j k) ∧ (∀ i j, d i j = 0 → i = j)}

instance (n : ℕ) : MeasurableSpace (FiniteDistanceMatrix n) := by
  unfold FiniteDistanceMatrix
  infer_instance

instance (n : ℕ) : Countable (FiniteDistanceMatrix n) := by
  unfold FiniteDistanceMatrix
  infer_instance

instance (n : ℕ) : MeasurableSingletonClass (FiniteDistanceMatrix n) := by
  unfold FiniteDistanceMatrix
  infer_instance

/-- Construct a metric from the integer matrix and the positive distance mesh. -/
@[instance_reducible] def FiniteDistanceMatrix.metric {n : ℕ} (d : FiniteDistanceMatrix n) (ε : ℝ) (hε : 0 < ε) :
    MetricSpace (Fin n) where
  dist i j := ε * (d.val i j : ℝ)
  dist_self i := by simp [d.property.1]
  dist_comm i j := by rw [d.property.2.1]
  dist_triangle i j k := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast d.property.2.2.1 i j k) hε.le
  eq_of_dist_eq_zero {i j} h := by
    apply d.property.2.2.2 i j
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hε.ne'

def finiteWeightMeasure {n : ℕ} (w : Fin n → ℕ) (η : ℝ) : Measure (Fin n) :=
  ∑ i, ENNReal.ofReal (η*(w i : ℝ)) • Measure.dirac i

instance {n : ℕ} (w : Fin n → ℕ) (η : ℝ) : IsFiniteMeasure (finiteWeightMeasure w η) := by
  constructor
  simp [finiteWeightMeasure, Measure.finsetSum_apply, ENNReal.sum_lt_top]

/-- The finite compact space with the specified metric and literal atomic
weights. The finite carrier has its ordinary discrete Borel sigma algebra. -/
def finiteMeasuredBall (n : ℕ) (ε : ℝ) (hε : 0 < ε) (d : FiniteDistanceMatrix (n+1))
    (w : Fin (n+1) → ℕ) (η : ℝ) : CompactPointedMeasured := by
  let m := d.metric ε hε
  let : MetricSpace (Fin (n+1)) := m
  let : TopologicalSpace (Fin (n+1)) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : DiscreteTopology (Fin (n+1)) := Finite.instDiscreteTopology
  exact {
    Carrier := Fin (n+1)
    metric := m
    measurable := inferInstance
    borel := ⟨borel_eq_top_of_discrete.symm⟩
    root := 0
    measure := finiteWeightMeasure w η
    compact := inferInstance
    finite := inferInstance }

/-- The reconstruction from the pair of finite integer distance/weight
matrices is a measurable map into the actual compact pointed GHP classes. -/
theorem measurable_finiteMeasuredBall (n : ℕ) (ε : ℝ) (hε : 0 < ε) (η : ℝ) :
    Measurable (fun c : FiniteDistanceMatrix (n+1) × (Fin (n+1) → ℕ) =>
      toCompactGHP (finiteMeasuredBall n ε hε c.1 c.2 η)) :=
  measurable_of_countable _

/-- Rounded pairwise distances on a fixed finite set of representatives. The
extra unit separates labels even when their quotient points coincide. -/
def roundedDistanceMatrix {X : Type} [PseudoMetricSpace X] {n : ℕ} (f : Fin n → X)
    (ε : ℝ) (hε : 0 < ε) : FiniteDistanceMatrix n := by
  refine ⟨fun i j => ⌈dist (f i) (f j) / ε⌉₊ + if i = j then 0 else 1, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp [hij, Ne.symm hij, dist_comm (f i) (f j)]
  · intro i j k
    have hDist : ⌈dist (f i) (f k) / ε⌉₊ ≤
        ⌈dist (f i) (f j) / ε⌉₊ + ⌈dist (f j) (f k) / ε⌉₊ := by
      apply (Nat.ceil_le_ceil (div_le_div_of_nonneg_right (dist_triangle _ _ _) hε.le)).trans
      rw [add_div]
      exact Nat.ceil_add_le _ _
    have hSep : (if i = k then 0 else 1) ≤
        (if i = j then 0 else 1) + (if j = k then 0 else 1) := by
      by_cases hij : i = j
      · subst j
        simp
      · by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hij,hik,hjk]
    exact (Nat.add_le_add hDist hSep).trans_eq (by dsimp only; ac_rfl)
  · intro i j h
    by_contra hij
    simp [hij] at h

/-- Each decoded entry differs from the actual source distance by at most
twice the chosen mesh. -/
theorem abs_dist_sub_roundedDistanceMatrix {X : Type} [PseudoMetricSpace X] {n : ℕ}
    (f : Fin n → X) (ε : ℝ) (hε : 0 < ε) (i j : Fin n) :
    |dist (f i) (f j) - ε * ((roundedDistanceMatrix f ε hε).val i j : ℝ)| ≤ 2*ε := by
  let t := dist (f i) (f j) / ε
  have ht : 0 ≤ t := div_nonneg dist_nonneg hε.le
  have hLow : dist (f i) (f j) ≤ ε * (⌈t⌉₊ : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp (Nat.le_ceil t)
  have hHi : ε * (⌈t⌉₊ : ℝ) ≤ dist (f i) (f j) + ε := by
    calc
      _ ≤ ε * (t+1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one ht).le hε.le
      _ = _ := by dsimp only [t]; field_simp
  have hSep₁ : (0 : ℝ) ≤ (↑(if i = j then 0 else 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSep₂ : (↑(if i = j then 0 else 1 : ℕ) : ℝ) ≤ 1 := by split_ifs <;> norm_num
  have h0 := mul_nonneg hε.le hSep₁
  have h1 := mul_le_mul_of_nonneg_left hSep₂ hε.le
  change |dist (f i) (f j) - ε * (↑(⌈t⌉₊ + if i = j then 0 else 1) : ℝ)| ≤ 2*ε
  rw [Nat.cast_add, mul_add, abs_of_nonpos (by linarith only [hLow,h0])]
  linarith only [hHi,h1]

/-- Round each original finite atomic weight downward. -/
def roundedWeights {n : ℕ} (ν : Measure (Fin n)) (η : ℝ) (i : Fin n) : ℕ :=
  ⌊(ν {i}).toReal/η⌋₊

theorem measurable_roundedWeights {α : Type*} [MeasurableSpace α] {n : ℕ}
    {ν : α → Measure (Fin n)} (hν : Measurable ν) (η : ℝ) :
    Measurable (fun a => roundedWeights (ν a) η) := by
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun a => (ν a {i}).toReal) :=
    ((Measure.measurable_coe (measurableSet_singleton i)).comp hν).ennreal_toReal
  exact Nat.floor_mono.measurable.comp (hi.div_const η)

private theorem roundedWeight_le {n : ℕ} (ν : Measure (Fin n)) [IsFiniteMeasure ν]
    {η : ℝ} (hη : 0 < η) (i : Fin n) :
    ENNReal.ofReal (η*(roundedWeights ν η i : ℝ)) ≤ ν {i} := by
  have h0 := Nat.floor_le (div_nonneg (ENNReal.toReal_nonneg (a := ν {i})) hη.le)
  have hm := (le_div_iff₀ hη).mp h0
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν {i})]
  exact ENNReal.ofReal_le_ofReal (by simpa [roundedWeights,mul_comm] using hm)

private theorem le_roundedWeight_add {n : ℕ} (ν : Measure (Fin n)) [IsFiniteMeasure ν]
    {η : ℝ} (hη : 0 < η) (i : Fin n) :
    ν {i} ≤ ENNReal.ofReal (η*(roundedWeights ν η i : ℝ)) + ENNReal.ofReal η := by
  have h0 := Nat.lt_floor_add_one ((ν {i}).toReal/η)
  have hm := (div_lt_iff₀ hη).mp h0
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν {i}), ← ENNReal.ofReal_add
    (mul_nonneg hη.le (Nat.cast_nonneg _)) hη.le]
  apply ENNReal.ofReal_le_ofReal
  unfold roundedWeights
  calc
    _ ≤ ((⌊(ν {i}).toReal/η⌋₊ : ℝ)+1)*η := hm.le
    _ = _ := by ring

/-- Each measurable set loses at most one mesh unit per label in the actual
finite measure. -/
theorem roundedMeasure_comparison {n : ℕ} (ν : Measure (Fin n)) [IsFiniteMeasure ν]
    {η : ℝ} (hη : 0 < η) (s : Set (Fin n)) :
    finiteWeightMeasure (roundedWeights ν η) η s ≤ ν s ∧
      ν s ≤ finiteWeightMeasure (roundedWeights ν η) η s +
        (n : ℝ≥0∞) * ENNReal.ofReal η := by
  classical
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  rw [← Measure.tsum_indicator_apply_singleton ν s hs, tsum_fintype]
  simp only [finiteWeightMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ s
    · simpa only [hi, ite_true] using roundedWeight_le ν hη i
    · simp [hi]
  · calc
      _ ≤ ∑ i : Fin n, ((if i ∈ s then ENNReal.ofReal (η*(roundedWeights ν η i : ℝ))
          else 0) + ENNReal.ofReal η) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ s
        · simpa only [hi, ite_true] using le_roundedWeight_add ν hη i
        · simp [hi]
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

/-- With one total unit of mass mesh split among all labels, every finite
set loses at most that one unit of mass. -/
theorem roundedMeasure_comparison_totalMesh {n : ℕ} (ν : Measure (Fin (n+1)))
    [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (s : Set (Fin (n+1))) :
    let η := ε / ((n+1 : ℕ) : ℝ)
    finiteWeightMeasure (roundedWeights ν η) η s ≤ ν s ∧
      ν s ≤ finiteWeightMeasure (roundedWeights ν η) η s + ENNReal.ofReal ε := by
  let η := ε / ((n+1 : ℕ) : ℝ)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hCast : ENNReal.ofReal (((n+1 : ℕ) : ℝ)) = ((n+1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.toReal_natCast (n+1), ENNReal.ofReal_toReal (by simp)]
  have hErr : ((n+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal η = ENNReal.ofReal ε := by
    calc
      _ = ENNReal.ofReal (((n+1 : ℕ) : ℝ)*η) := by
        rw [ENNReal.ofReal_mul (by positivity), hCast]
      _ = _ := by congr 1; dsimp only [η]; field_simp
  simpa only [hErr] using roundedMeasure_comparison ν hη s

end WP.V5.Local.BallBorel
