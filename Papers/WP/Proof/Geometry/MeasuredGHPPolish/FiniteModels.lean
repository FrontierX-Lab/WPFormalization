import Papers.WP.Proof.Geometry.CompactFiniteApproximation
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! The actual compact GHP quotient has a countable dense family obtained
by rounding finite distance tables and the masses of Borel net cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory Finset TopologicalSpace
open scoped ENNReal

namespace WP.V5.MeasuredGeometry.PolishConstruction

open CompactProper

private structure FiniteMetricTable (n : ℕ) where
  value : Fin (n + 1) → Fin (n + 1) → ℕ
  self : ∀ i, value i i = 0
  symm : ∀ i j, value i j = value j i
  triangle : ∀ i j k, value i k ≤ value i j + value j k
  separated : ∀ i j, value i j = 0 → i = j

private instance (n : ℕ) : Countable (FiniteMetricTable n) := by
  apply Function.Injective.countable (f := FiniteMetricTable.value (n := n))
  intro x y h
  cases x
  cases y
  cases h
  rfl

private def resolution (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

private theorem resolution_pos (k : ℕ) : 0 < resolution k := by dsimp [resolution]; positivity

private def roundedDistances {A : Type*} [MetricSpace A] {n : ℕ} (c : Fin (n + 1) → A)
    (ε : ℝ) (hε : 0 < ε) : FiniteMetricTable n where
  value i j := ⌈dist (c i) (c j) / ε⌉₊ + (if i = j then 0 else 1)
  self i := by simp
  symm i j := by
    rw [dist_comm (c i) (c j)]
    by_cases hij : i = j
    · subst j
      rfl
    · simp [hij, show j ≠ i from fun e => hij e.symm]
  triangle i j k := by
    have hDist : ⌈dist (c i) (c k) / ε⌉₊ ≤
        ⌈dist (c i) (c j) / ε⌉₊ + ⌈dist (c j) (c k) / ε⌉₊ := by
      calc
        _ ≤ ⌈(dist (c i) (c j) + dist (c j) (c k)) / ε⌉₊ :=
          Nat.ceil_mono ((div_le_div_iff_of_pos_right hε).mpr (dist_triangle _ _ _))
        _ ≤ _ := by rw [add_div]; exact Nat.ceil_add_le _ _
    have hDisc : (if i = k then (0 : ℕ) else 1) ≤
        (if i = j then 0 else 1) + (if j = k then 0 else 1) := by
      by_cases hij : i = j
      · subst j
        simp
      · by_cases hjk : j = k
        · subst k
          simp
        · by_cases hik : i = k <;> simp [hij, hjk, hik]
    omega
  separated i j h := by
    by_contra he
    rw [ite_eq_right he] at h
    omega

@[instance_reducible]
private def tableMetric {n : ℕ} (d : FiniteMetricTable n) (ε : ℝ) (hε : 0 < ε) :
    MetricSpace (Fin (n + 1)) :=
  distanceMetric (fun i j => ε * (d.value i j : ℝ))
    (fun i => by rw [d.self i]; simp)
    (fun i j => by rw [d.symm i j])
    (fun i j k => by
      rw [← mul_add, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast d.triangle i j k) hε.le)
    (fun i j hij => d.separated i j (by
      rcases mul_eq_zero.mp hij with hzero | hzero
      · exact (hε.ne' hzero).elim
      · exact_mod_cast hzero))

private def tableMeasure {n : ℕ} [MeasurableSpace (Fin (n + 1))]
    (w : Fin (n + 1) → ℕ) (ε : ℝ) : Measure (Fin (n + 1)) :=
  Measure.sum fun i => ENNReal.ofReal ((w i : ℝ) * ε / (n + 1 : ℝ)) • Measure.dirac i

private def tableModel (k : ℕ) {n : ℕ} (d : FiniteMetricTable n)
    (w : Fin (n + 1) → ℕ) : CompactPointedMeasured := by
  let : MetricSpace (Fin (n + 1)) := tableMetric d (resolution k) (resolution_pos k)
  let : BorelSpace (Fin (n + 1)) := ⟨borel_eq_top_of_discrete.symm⟩
  refine ⟨⟨Fin (n + 1), inferInstance, inferInstance, inferInstance, 0,
    tableMeasure w (resolution k)⟩, inferInstance, ?_⟩
  constructor
  change tableMeasure w (resolution k) univ < ∞
  rw [tableMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i hi
  simp

private abbrev TableCode := Σ _k : ℕ, Σ n : ℕ, FiniteMetricTable n × (Fin (n + 1) → ℕ)

private def codeClass : TableCode → CompactGHP :=
  fun ⟨k, _n, d, w⟩ => toCompactGHP (tableModel k d w)

private theorem tableMeasure_approx {n : ℕ} [MeasurableSpace (Fin (n + 1))]
    [MeasurableSingletonClass (Fin (n + 1))] (μ : Measure (Fin (n + 1))) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (s : Set (Fin (n + 1))) (hs : MeasurableSet s) :
    let w := fun i => ⌊(μ {i}).toReal / (ε / (n + 1 : ℝ))⌋₊
    tableMeasure w ε s ≤ μ s ∧ μ s ≤ tableMeasure w ε s + ENNReal.ofReal ε := by
  classical
  let u := ε / (n + 1 : ℝ)
  have hu : 0 < u := div_pos hε (by positivity)
  let w := fun i : Fin (n + 1) => ⌊(μ {i}).toReal / u⌋₊
  let a := fun i : Fin (n + 1) => ENNReal.ofReal ((w i : ℝ) * u)
  have ha (i : Fin (n + 1)) : a i ≤ μ {i} ∧ μ {i} ≤ a i + ENNReal.ofReal u := by
    have hm : μ {i} ≠ ∞ := (measure_lt_top _ _).ne
    have hFloor := Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hu.le :
      0 ≤ (μ {i}).toReal / u)
    have hNext := Nat.lt_floor_add_one ((μ {i}).toReal / u)
    have hDown : (w i : ℝ) * u ≤ (μ {i}).toReal := (le_div_iff₀ hu).mp hFloor
    have hUp : (μ {i}).toReal ≤ (w i : ℝ) * u + u := by
      have h := (div_lt_iff₀ hu).mp hNext
      dsimp only [w]
      linarith only [h]
    rw [← ENNReal.ofReal_toReal hm]
    refine ⟨ENNReal.ofReal_le_ofReal hDown, ?_⟩
    rw [show a i = ENNReal.ofReal ((w i : ℝ) * u) from rfl,
      ← ENNReal.ofReal_add (by positivity) hu.le]
    exact ENNReal.ofReal_le_ofReal hUp
  have hsum (w' : Fin (n + 1) → ℝ≥0∞) :
      (Measure.sum (fun i => w' i • Measure.dirac i)) s =
        ∑ i, if i ∈ s then w' i else 0 := by
    rw [Measure.sum_apply _ hs, tsum_fintype]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases his : i ∈ s <;> simp [Measure.dirac_apply' _ hs, his]
  change tableMeasure w ε s ≤ μ s ∧ μ s ≤ tableMeasure w ε s + ENNReal.ofReal ε
  have hw : tableMeasure w ε = Measure.sum (fun i => a i • Measure.dirac i) := by
    unfold tableMeasure a u
    simp only [mul_div_assoc]
  rw [hw, hsum, ← Measure.sum_smul_dirac μ, hsum]
  refine ⟨Finset.sum_le_sum (fun i _ => ?_), ?_⟩
  · by_cases hi : i ∈ s
    · simpa [hi] using (ha i).1
    · simp [hi]
  · calc
      _ ≤ (∑ i : Fin (n + 1), ((if i ∈ s then a i else 0) + ENNReal.ofReal u)) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases his : i ∈ s
        · simpa only [ite_eq_left his] using (ha i).2
        · simp [his]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast]
        push_cast
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (n + 1 : ℝ))]
        congr 1
        dsimp only [u]
        field_simp

private theorem exists_code_approximation (X : CompactPointedMeasured) (k : ℕ) :
    ∃ a : TableCode, compactGHPDistance (toCompactGHP X) (codeClass a) ≤ 5 * resolution k := by
  classical
  let ε := resolution k
  have hε : 0 < ε := resolution_pos k
  obtain ⟨n, c, assign, hc, hA, hNear⟩ := exists_borel_finite_net X.root hε
  let μ := X.measure.map assign
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let d := roundedDistances c ε hε
  let w := fun i : Fin (n + 1) => ⌊(μ {i}).toReal / (ε / (n + 1 : ℝ))⌋₊
  let Y := tableModel k d w
  refine ⟨⟨k, n, d, w⟩, ?_⟩
  change compactGHPDistance (toCompactGHP X) (toCompactGHP Y) ≤ 5 * ε
  have hRep : compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq X Y
  rw [hRep]
  refine compactGHP_le_of_label_approximation X Y X.measure id assign c id (0 : Fin (n + 1))
    hε hc rfl ?_ Function.surjective_id Function.surjective_id (fun x => (hNear x).le)
    measurable_id hA Measure.map_id ?_
  · intro i j
    have hx : 0 ≤ dist (c i) (c j) / ε := div_nonneg dist_nonneg hε.le
    have hlo := (div_le_iff₀ hε).mp (Nat.le_ceil (dist (c i) (c j) / ε))
    have hu : (⌈dist (c i) (c j) / ε⌉₊ : ℝ) * ε < dist (c i) (c j) + ε := by
      have h := Nat.ceil_lt_add_one hx
      have := (lt_div_iff₀ hε).mp (show (⌈dist (c i) (c j) / ε⌉₊ : ℝ) <
        (dist (c i) (c j) + ε) / ε from by
          rw [add_div, div_self hε.ne']; exact h)
      exact this
    change |dist (c i) (c j) - ε * (d.value i j : ℝ)| ≤ 2 * ε
    dsimp only [d, roundedDistances]
    push_cast
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hij]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro s hs
    change tableMeasure w ε s ≤ μ s ∧ μ s ≤ tableMeasure w ε s + ENNReal.ofReal ε
    exact tableMeasure_approx μ hε s hs

/-- The original compact GHP topology has a countable dense family. -/
theorem compactGHP_separable : SeparableSpace CompactGHP := by
  let : MetricSpace CompactGHP := compactClassMetric
  apply SeparableSpace.of_denseRange codeClass
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  obtain ⟨X, rfl⟩ := Quot.exists_rep x
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 5 by positivity)
  obtain ⟨a, ha⟩ := exists_code_approximation X k
  refine ⟨a, ?_⟩
  change compactGHPDistance (toCompactGHP X) (codeClass a) < ε
  exact ha.trans_lt (by change resolution k < ε / 5 at hk; linarith)

end WP.V5.MeasuredGeometry.PolishConstruction
