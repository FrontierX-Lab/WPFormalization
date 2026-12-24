import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularDivided

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem line_slope (Q A : Alt d 2) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Q + t • A) A x := by
  simpa only [one_smul] using ((hasDerivAt_id' x).smul_const A).const_add Q

theorem power_slope (Q T : Alt d 2) (x : ℝ) (j : ℕ) :
    HasDerivAt (fun t : ℝ => power (Q + t • T) (j + 1))
      (crossed (Q + x • T) (Q + x • T) T j) x := by
  induction j with
  | zero =>
    let L : Alt d 2 →L[ℝ] Alt d 2 := W 0 2 (power Q 0)
    exact L.hasFDerivAt.comp_hasDerivAt x (line_slope Q T x)
  | succ j ih =>
    let L : Alt d (2 * (j + 1)) →L[ℝ] Alt d 2 →L[ℝ] Alt d (2 * (j + 2)) := W _ _
    exact (L.hasFDerivAt.comp_hasDerivAt x ih).clm_apply (line_slope Q T x)

theorem segment_slope (Q A T : Alt d 2) (x : ℝ) (j : ℕ) :
    HasDerivAt (fun t : ℝ => t • crossed Q (Q + t • A) T j)
      (crossed (Q + x • A) (Q + x • A) T j) x := by
  induction j with
  | zero =>
    have hv := (hasDerivAt_id' x).smul_const (W 0 2 (power Q 0) T)
    rw [one_smul] at hv
    exact hv
  | succ j ih =>
    let L : Alt d (2 * (j + 1)) →L[ℝ] Alt d 2 →L[ℝ] Alt d (2 * (j + 2)) := W _ _
    let G := W (2 * (j + 1)) 2 (power Q (j + 1)) T
    let U := Q + x • A
    have hv : L (x • crossed Q U T j) A =
        W (2 * (j + 1)) 2 (power U (j + 1)) T - G := by
      have hh := crossed_step Q U T j
      rw [show U - Q = x • A by simp [U],map_smul] at hh
      rw [map_smul,_root_.smul_apply]
      exact hh
    have ht := ((L.hasFDerivAt.comp_hasDerivAt x ih).clm_apply (line_slope Q A x)).add
      ((hasDerivAt_id' x).smul_const G)
    change HasDerivAt (fun t : ℝ => L (t • crossed Q (Q + t • A) T j) (Q + t • A) + t • G)
      (L (crossed U U T j) U + L (x • crossed Q U T j) A + (1 : ℝ) • G) x at ht
    rw [hv,one_smul,add_assoc (L (crossed U U T j) U),sub_add_cancel] at ht
    have he : (fun t : ℝ => t • crossed Q (Q + t • A) T (j + 1)) =
        fun t : ℝ => L (t • crossed Q (Q + t • A) T j) (Q + t • A) + t • G := by
      funext t
      rw [crossed,smul_add,map_smul,_root_.smul_apply]
      rfl
    rw [he]
    exact ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
