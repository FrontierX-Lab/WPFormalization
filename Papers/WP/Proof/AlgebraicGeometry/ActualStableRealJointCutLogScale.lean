import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleTraceEstimate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryConcave

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



def radius (n : ℕ) := Real.exp (-(n : ℝ))

def level (n : ℕ) := Real.log (1 + Real.log ((n : ℝ) + 4))

def step (n : ℕ) := level (n + 1) - level n

theorem radius_pos (n : ℕ) : 0 < radius n := Real.exp_pos _

theorem radius_le (n : ℕ) : radius n ≤ 1 :=
  Real.exp_le_one_iff.mpr (by simp)

theorem radius_tendsto : Tendsto radius atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
      Eventually.of_forall radius_pos⟩

theorem radius_half {i j : ℕ} (h : i < j) : radius j ≤ radius i / 2 := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
  have hb : Real.exp (-(j : ℝ)) * Real.exp 1 ≤ radius i := by
    rw [← Real.exp_add,radius,Real.exp_le_exp]
    linarith
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((mul_le_mul_of_nonneg_left he (radius_pos j).le).trans hb)

theorem level_top : Tendsto level atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)))

theorem step_positive (n : ℕ) : 0 < step n := by
  have h : 0 ≤ Real.log ((n : ℝ) + 4) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply sub_pos.mpr
  apply Real.log_lt_log (by positivity : 0 < 1 + Real.log ((n : ℝ) + 4))
  exact add_lt_add_right (Real.log_lt_log (by positivity) (by push_cast; linarith)) _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
