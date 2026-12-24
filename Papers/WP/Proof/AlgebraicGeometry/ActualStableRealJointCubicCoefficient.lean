import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCut

/-! The fourth-order coefficient of the physical exterior mass defect. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials

open Filter Set
open scoped _root_.Topology

def density (r : ℝ) :=
  let a := 2 * Real.pi ^ 2
  a ^ 3 / 576 * (a ^ 3 / 2 + a ^ 2 * (r ^ 2 / 2) +
    3 / 4 * a * (r ^ 2 / 2) ^ 2 + (r ^ 2 / 2) ^ 3 / 5)

theorem cut_coefficient (P : PsiTheory) :
    Tendsto (fun r => cutGap r / r ^ 4) (𝓝[>] (0 : ℝ))
      (𝓝 (mixedGap P 3 [4,4] 0 * ((2 * Real.pi ^ 2) ^ 6 / 1152))) := by
  have hc : Continuous (fun r => mixedGap P 3 [4,4] 0 * density r) := by
    unfold density
    dsimp only
    fun_prop
  have h₀ : density 0 = (2 * Real.pi ^ 2) ^ 6 / 1152 := by
    simp [density]
    ring
  rw [← h₀]
  refine (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ShortExit.bound_pos)] with r hr hl hh
  have hr' : 0 < r := hr
  rw [cut_error P hr' (le_of_lt hl) (le_of_lt hh),eq_div_iff (by positivity)]
  unfold density primitive
  dsimp only
  ring

theorem cut_limit_iff :
    Tendsto (fun r => cutGap r / r ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔ FourFour := by
  rw [four_iff_zero topologicalPsiTheory]
  have h := cut_coefficient topologicalPsiTheory
  constructor
  · intro hz
    exact (mul_eq_zero.mp (tendsto_nhds_unique h hz)).resolve_right (by positivity)
  · intro he
    rwa [he,zero_mul] at h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
