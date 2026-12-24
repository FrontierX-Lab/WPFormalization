import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicResponse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinInterval

/-! The discrepancy of a two-cusp cut at a single positive radius. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials

open Filter Set
open scoped _root_.Topology

def primitive (t : ℝ) : ℝ :=
  let a := 2 * Real.pi ^ 2
  a ^ 3 / 144 * (a ^ 3 / 2 * t ^ 2 + a ^ 2 * t ^ 3 +
    3 / 4 * a * t ^ 4 + t ^ 5 / 5)

theorem primitive_pos {t : ℝ} (ht : 0 < t) : 0 < primitive t := by
  unfold primitive
  dsimp only
  positivity

theorem primitive_deriv (r : ℝ) :
    HasDerivAt (fun x => primitive (x ^ 2 / 2)) (r * response (r ^ 2 / 2)) r := by
  let a := 2 * Real.pi ^ 2
  have h := ((hasDerivAt_id' r).pow 2).div_const 2
  convert ((((h.pow 2).const_mul (a ^ 3 / 2)).add ((h.pow 3).const_mul (a ^ 2))).add
    ((h.pow 4).const_mul (3 / 4 * a)) |>.add ((h.pow 5).div_const 5)).const_mul
      (a ^ 3 / 144) using 1
  · rfl
  unfold response
  dsimp [a]
  ring

theorem response_integral (R : ℝ) :
    (∫ x in (0 : ℝ)..R, x * response (x ^ 2 / 2)) = primitive (R ^ 2 / 2) := by
  have hc : Continuous (fun x : ℝ => x * response (x ^ 2 / 2)) := by
    unfold response
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_deriv x) (hc.intervalIntegrable 0 R)]
  simp [primitive]

local notation "H" => (by decide : 2 < 2 * 3 + (0 + 1))
local notation "Z" => (0 : Fin (0 + 1) → ℝ)
local notation "U" => Function.update (Z) 0
local notation "N" => WP.boundaryVolumeModel topologicalPsiTheory

def cutGap (R : ℝ) :=
  Drop.capVolume (g := 3) H 0 Z (R ^ 2 / 2) -
    ShortExit.outside (g := 3) (n := 0) H 0 R

theorem cut_error (P : PsiTheory) {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ ShortExit.bound) :
    cutGap R = mixedGap P 3 [4,4] 0 * primitive (R ^ 2 / 2) := by
  obtain ⟨hu,hv⟩ := analytic_axis 3 0 (Z)
  have hf : Continuous (fun x : ℝ => x * boundaryValue 3 1 ((U) x)) :=
    continuous_id.mul (continuous_iff_continuousAt.mpr fun x => (hu x trivial).continuousAt)
  have hg : Continuous (fun x : ℝ => x * (N) 3 1 ((U) x)) :=
    continuous_id.mul (continuous_iff_continuousAt.mpr fun x => (hv x trivial).continuousAt)
  rw [cutGap, ShortExit.exact_cut _ _ hr hl hh, Drop.cap_length_integral,
    ShortExit.zero_opened, sub_sub_sub_cancel_left,
    ← intervalIntegral.integral_sub (hg.intervalIntegrable 0 R) (hf.intervalIntegrable 0 R),
    ← response_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.le]
  intro x hx
  have he := physical_error P ((U) x) (update_nonneg (fun _ => le_rfl) 0 hx.1)
  rw [ShortExit.numeric (g := 3) (n := 0) H x hx.1,Function.update_self] at he
  dsimp only at he ⊢
  rw [← mul_sub,he,mul_left_comm]

theorem cut_iff_pivot {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ ShortExit.bound) :
    ShortExit.outside (g := 3) (n := 0) H 0 R =
      Drop.capVolume (g := 3) H 0 Z (R ^ 2 / 2) ↔ FourFour := by
  have ht : 0 < primitive (R ^ 2 / 2) := primitive_pos (by positivity)
  rw [eq_comm, ← sub_eq_zero, ← cutGap, cut_error topologicalPsiTheory hr hl hh,
    mul_eq_zero, or_iff_left ht.ne',four_iff_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
