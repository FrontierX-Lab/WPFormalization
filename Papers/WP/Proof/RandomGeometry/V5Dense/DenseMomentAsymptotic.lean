import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentCritical
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEndpointVariance

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseM2
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.HigherOrder.V5
open scoped Topology

/-- Identifies the fold constant with the paper's b=-X''(y0).
The fold coordinate's own b is a different, internal constant. -/
theorem criticalFold_moment_constant (d : Analysis.CriticalFoldData) :
    2/d.c = Real.sqrt (2/(criticalB*xCritical)) := by
  have hs : (2/d.c)^2 = 2/(criticalB*xCritical) := by
    calc
      (2/d.c)^2 = 4*d.b/criticalB^2 := by
        rw [d.c_eq]
        field_simp [Analysis.criticalB_pos.ne',(Real.sqrt_pos.mpr d.b_pos).ne']
        nlinarith [Real.sq_sqrt d.b_pos.le]
      _ = _ := by
        rw [d.b_eq]
        field_simp [Analysis.criticalB_pos.ne',Analysis.critical_x_pos.ne']
        ring
  exact ((Real.sqrt_eq_iff_eq_sq (div_pos (by norm_num) (mul_pos Analysis.criticalB_pos Analysis.critical_x_pos)).le (div_pos (by norm_num) d.c_pos).le).mpr hs.symm).symm

/-- The original M2 critical leading constant, with no chosen fold data in
the statement and no own asymptotic assumption. -/
theorem momentTwo_critical_leading (P : PsiTheory) :
    Tendsto (fun x : ℝ => Real.sqrt (1-x/xCritical)*areaMoment P 2 x)
      (𝓝[<] xCritical) (𝓝 (Real.sqrt (2/(criticalB*xCritical)))) := by
  obtain ⟨d⟩ := Analysis.exists_criticalFoldData
  simpa only [criticalFold_moment_constant d] using sqrt_deficit_momentTwo P d

/-- The same leading asymptotic evaluated at the paper's ACTUAL integer
saddle under n/g→infinity. No subcubic hypothesis is used. -/
theorem dense_momentTwo_critical_leading (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => Real.sqrt (denseEpsilon g (n g))*areaMoment P 2 (primitiveSaddleX g (n g)))
      atTop (𝓝 (Real.sqrt (2/(criticalB*xCritical)))) :=
  (momentTwo_critical_leading P).comp (DenseShifts.dense_saddle_tendsto_left n hn)

#print axioms criticalFold_moment_constant
#print axioms momentTwo_critical_leading
#print axioms dense_momentTwo_critical_leading
end WP.V5.DenseM2
