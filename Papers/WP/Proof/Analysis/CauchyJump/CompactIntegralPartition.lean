module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

/-- A finite measurable partition of a compact real set with a sample point
at distance less than the specified radius from each point of its cell. -/
structure CompactIntegralPartition (K : Set ℝ) (δ : ℝ) where
  centers : Finset K
  cell : K → Set ℝ
  measurable_cell : ∀ y ∈ centers, MeasurableSet (cell y)
  cell_subset : ∀ y ∈ centers, cell y ⊆ K
  cell_dist : ∀ y ∈ centers, ∀ x ∈ cell y, dist x (y : ℝ) < δ
  pairwise_cell : (centers : Set K).PairwiseDisjoint cell
  cover : K = ⋃ y ∈ centers, cell y

theorem compactIntegralPartition_nonempty {K : Set ℝ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (CompactIntegralPartition K δ) := by
  classical
  let B (y : K) := Metric.ball (y : ℝ) δ
  have hCover : K ⊆ ⋃ y : K, B y := by
    intro x hx
    exact mem_iUnion_of_mem ⟨x, hx⟩ (Metric.mem_ball_self hδ)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover B (fun _ ↦ Metric.isOpen_ball) hCover
  let C (y : K) := K ∩ (B y \ ⋃ z ∈ S.filter (fun z ↦ z < y), B z)
  refine ⟨⟨S, C, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y _
    exact hK.measurableSet.inter (Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet))
  · exact fun _ _ _ hx ↦ hx.1
  · exact fun _ _ _ hx ↦ hx.2.1
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩, hxi.2.1⟩)
    · exact hxi.2.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hgt⟩, hxj.2.1⟩)
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hS hx)
      let U := S.filter fun y ↦ x ∈ B y
      have hU : U.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
      let y₀ := U.min' hU
      have hy₀ : y₀ ∈ U := Finset.min'_mem U hU
      have hy₀' := Finset.mem_filter.mp hy₀
      refine mem_iUnion₂.mpr ⟨y₀, hy₀'.1, hx, hy₀'.2, ?_⟩
      intro hx'
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx'
      have hz' := Finset.mem_filter.mp hz
      exact (not_lt_of_ge (Finset.min'_le U z (Finset.mem_filter.mpr ⟨hz'.1, hxz⟩))) hz'.2
    · intro hx
      obtain ⟨y, _, hxy⟩ := mem_iUnion₂.mp hx
      exact hxy.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Finite sample averages approximate the actual integral whenever the
integrand oscillates by at most e within each cell. -/
theorem CompactIntegralPartition.norm_integral_sub_weighted_sum_le
    {K : Set ℝ} {δ e : ℝ} (hK : IsCompact K) (P : CompactIntegralPartition K δ)
    {f : ℝ → E} (hf : ContinuousOn f K)
    (he : ∀ y ∈ P.centers, ∀ x ∈ P.cell y, ‖f x - f y‖ ≤ e) :
    ‖(∫ x in K, f x) - ∑ y ∈ P.centers, volume.real (P.cell y) • f y‖ ≤
      volume.real K * e := by
  have hInt : IntegrableOn f K volume := hf.integrableOn_compact hK
  have hCell (y : K) (hy : y ∈ P.centers) : IntegrableOn f (P.cell y) volume :=
    hInt.mono_set (P.cell_subset y hy)
  have hFinite (y : K) (hy : y ∈ P.centers) : volume (P.cell y) ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono (P.cell_subset y hy))
  have hSum := integral_biUnion_finset P.centers P.measurable_cell P.pairwise_cell hCell
  rw [← P.cover] at hSum
  rw [hSum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hBound (y : K) (hy : y ∈ P.centers) :
      ‖(∫ x in P.cell y, f x) - volume.real (P.cell y) • f y‖ ≤ volume.real (P.cell y) * e := by
    rw [← setIntegral_const (f y), ← integral_sub (hCell y hy) (integrableOn_const (hFinite y hy))]
    calc
      _ ≤ ∫ x in P.cell y, ‖f x - f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in P.cell y, e :=
        setIntegral_mono_on ((hCell y hy).sub (integrableOn_const (hFinite y hy))).norm
          (integrableOn_const (hFinite y hy)) (P.measurable_cell y hy) (he y hy)
      _ = _ := by simp only [setIntegral_const, smul_eq_mul]
  calc
    ∑ y ∈ P.centers, ‖(∫ x in P.cell y, f x) - volume.real (P.cell y) • f y‖
        ≤ ∑ y ∈ P.centers, volume.real (P.cell y) * e := Finset.sum_le_sum hBound
    _ = volume.real K * e := by
      have hMass := integral_biUnion_finset (f := fun _ : ℝ ↦ (1 : ℝ)) P.centers
        P.measurable_cell P.pairwise_cell (fun y hy ↦ integrableOn_const (hFinite y hy))
      rw [← P.cover] at hMass
      simp only [setIntegral_const, smul_eq_mul, mul_one] at hMass
      rw [← Finset.sum_mul, ← hMass]

end WP.V5.Task2.CriticalMoving.CauchyJump
