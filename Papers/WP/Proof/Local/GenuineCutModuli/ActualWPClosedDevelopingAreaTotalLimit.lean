import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convergence away from the original mark, together with control of its
shrinking physical disks, gives convergence of the whole closed area. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Recover the total of the actual area measures from convergence on the
complement of arbitrarily small marked disks and uniform control of the omitted mass. -/
theorem actualWPClosedDevelopingAreaTotalLimit
    {X H : Type*} [MeasurableSpace X]
    (μ : H → Measure X) (μ₀ : Measure X) [IsFiniteMeasure μ₀] [∀ t, IsFiniteMeasure (μ t)]
    (l : Filter H)
    (hPieces : ∀ ε : ℝ, 0 < ε →
      ∃ R : Set X, MeasurableSet R ∧ (μ₀ R).toReal < ε ∧
        (∀ᶠ t in l, ((μ t) R).toReal < ε) ∧
        Tendsto (fun t => ((μ t) Rᶜ).toReal) l (𝓝 (μ₀ Rᶜ).toReal)) :
    Tendsto (fun t => ((μ t) univ).toReal) l (𝓝 (μ₀ univ).toReal) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hThird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨R, hR, hR₀, hRpar, hLimit⟩ := hPieces (ε / 3) hThird
  have hSum (ν : Measure X) [IsFiniteMeasure ν] :
      (ν univ).toReal = (ν Rᶜ).toReal + (ν R).toReal := by
    change ν.real univ = ν.real Rᶜ + ν.real R
    rw [add_comm]
    exact (measureReal_add_measureReal_compl (μ := ν) hR).symm
  filter_upwards [hRpar, Metric.tendsto_nhds.mp hLimit (ε / 3) hThird] with t ht hNear
  rw [hSum (μ t), hSum μ₀, Real.dist_eq]
  rw [Real.dist_eq] at hNear
  let a := ((μ t) Rᶜ).toReal
  let a₀ := (μ₀ Rᶜ).toReal
  let b := ((μ t) R).toReal
  let b₀ := (μ₀ R).toReal
  change |(a + b) - (a₀ + b₀)| < ε
  have hEq : (a + b) - (a₀ + b₀) = (a - a₀) + (b - b₀) := by ring
  rw [hEq]
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hb₀ : 0 ≤ b₀ := ENNReal.toReal_nonneg
  have hInner : |b - b₀| ≤ b + b₀ := by
    simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hb, abs_of_nonneg hb₀]
      using (abs_add_le b (-b₀))
  have hOuter : |a - a₀| < ε / 3 := hNear
  have ht' : b < ε / 3 := ht
  have hR' : b₀ < ε / 3 := hR₀
  calc
    |(a - a₀) + (b - b₀)| ≤ |a - a₀| + |b - b₀| := abs_add_le _ _
    _ ≤ |a - a₀| + (b + b₀) := add_le_add le_rfl hInner
    _ < ε := by linarith only [hOuter, ht', hR']

/-- Convergence on a finite partition of the puncture's compact
complement is sufficient for convergence of the whole original area. -/
theorem actualWPClosedDevelopingAreaTotalLimit_of_finite_partition
    {X H : Type*} [MeasurableSpace X]
    (μ : H → Measure X) (μ₀ : Measure X) [IsFiniteMeasure μ₀] [∀ t, IsFiniteMeasure (μ t)]
    (l : Filter H)
    (hPieces : ∀ ε : ℝ, 0 < ε →
      ∃ R : Set X, MeasurableSet R ∧ (μ₀ R).toReal < ε ∧
        (∀ᶠ t in l, ((μ t) R).toReal < ε) ∧
        ∃ n : ℕ, ∃ S : Fin n → Set X, (∀ i, MeasurableSet (S i)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧ Rᶜ = ⋃ i, S i ∧
          ∀ i, Tendsto (fun t => ((μ t) (S i)).toReal) l (𝓝 (μ₀ (S i)).toReal)) :
    Tendsto (fun t => ((μ t) univ).toReal) l (𝓝 (μ₀ univ).toReal) := by
  apply actualWPClosedDevelopingAreaTotalLimit μ μ₀ l
  intro ε hε
  obtain ⟨R, hR, hR₀, hRpar, n, S, hS, hDisj, hCover, hLimit⟩ := hPieces ε hε
  refine ⟨R, hR, hR₀, hRpar, ?_⟩
  have hSplit (ν : Measure X) [IsFiniteMeasure ν] :
      (ν Rᶜ).toReal = ∑ i, (ν (S i)).toReal := by
    change ν.real Rᶜ = ∑ i, ν.real (S i)
    rw [hCover]
    exact measureReal_iUnion_fintype hDisj hS (fun i => measure_ne_top ν (S i))
  simp_rw [hSplit]
  exact tendsto_finsetSum Finset.univ fun i _ => hLimit i

end WP.V5.GenuineChildCut
