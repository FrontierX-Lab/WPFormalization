import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasPartitionConnection
import Papers.WP.Proof.External.Classical.ActualComplementaryLineCutoffs

/-! A smooth section gives an invariant squared length using the original
partition gauges. Squaring the weights avoids a sign assumption. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {L : OpenComplexLineFrames C}

structure OpenLineSection (L : OpenComplexLineFrames C) where
  coord : I → E → ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (coord i) (C.chart i)
  transform : ∀ a x, x ∈ C.overlap a →
    L.changeFrame a x * coord (C.source a) x = coord (C.target a) (C.arrow a x)

namespace OpenLineSection

variable (s : OpenLineSection L) {J : Type} [Fintype J] (P : OpenComplexLinePartition L J)

def size (i : I) (x : E) : ℝ :=
  ∑ j, P.weight i j x ^ 2 * ‖P.gauge i j x * s.coord i x‖ ^ 2

theorem size_nonneg (i : I) (x : E) : 0 ≤ s.size P i x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem size_pos {i : I} {x : E} (hx : x ∈ C.chart i) (h : s.coord i x ≠ 0) :
    0 < s.size P i x := by
  obtain ⟨j, hj, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((P.weightSum i x hx).trans_ne one_ne_zero)
  have hu : x ∈ P.domain i j := by
    by_contra hn
    exact hw (P.weightZero i j x hx hn).eq_of_nhds
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨j, hj, mul_pos (sq_pos_of_ne_zero hw)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mul_ne_zero (P.gaugeNonzero i j x hu) h)))⟩

theorem size_zero {i : I} {x : E} (h : s.coord i x = 0) : s.size P i x = 0 := by
  simp [size, h]

theorem size_transform (a : A) (x : E) (hx : x ∈ C.overlap a) :
    s.size P (C.source a) x = s.size P (C.target a) (C.arrow a x) := by
  unfold size
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← P.weightInvariant a x hx j]
  by_cases h : P.weight (C.source a) j x = 0
  · simp [h]
  rw [(P.gaugeOverlap a x hx j h).eq_of_nhds, ← s.transform a x hx]
  simp only [mul_comm (L.changeFrame a x), mul_assoc]

theorem size_smooth (i : I) : ContDiffOn ℝ ∞ (s.size P i) (C.chart i) := by
  unfold size
  refine ContDiffOn.sum fun j _ x hx => ?_
  by_cases hu : x ∈ P.domain i j
  · have hc := (P.gaugeSmooth i j).contDiffAt ((P.domainOpen i j).mem_nhds hu)
    exact ((P.weightSmooth i j).pow 2 x hx).mul
      ((hc.contDiffWithinAt.mul (s.smooth i x hx)).norm_sq ℝ)
  apply ContDiffAt.contDiffWithinAt
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [P.weightZero i j x hx hu] with y hy
  change P.weight i j y = 0 at hy
  simp [hy]

end OpenLineSection

end WP.Geometry.Cohomology
