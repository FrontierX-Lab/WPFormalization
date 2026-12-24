import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHeight

/-! A smooth quadratic term supplies the background norm in the trace estimate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {f : Model d → ℂ}

def penalty (x : E) := ∑ k, -(x k)^2

theorem penalty_smooth : ContDiff ℝ ∞ (penalty (d := d)) :=
  ContDiff.sum fun k _ => ((contDiff_apply ℝ ℝ k).pow 2).neg

theorem penalty_second (x u : E) :
    dir u (dir u penalty) x = ∑ k, -(2 * (u k)^2) := by
  let s (k : Fin (2*d)) (y : E) := -(y k)^2
  have hs : ∀ᶠ y in 𝓝 x, ∀ k, ContDiffAt ℝ ∞ (s k) y :=
    Eventually.of_forall fun _ k => ((contDiff_apply ℝ ℝ k).contDiffAt.pow 2).neg
  refine (second_sum_at hs u).trans (Finset.sum_congr rfl fun k _ => ?_)
  let L : E →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have he : dir u (s k) = -(fun y => 2 * L y * L u) := by
    funext y
    have h := ((L.hasFDerivAt (x := y)).pow 2).neg
    change fderiv ℝ (-(fun z => (L z)^2)) y u = -(2 * L y * L u)
    rw [h.fderiv]
    norm_num [_root_.neg_apply, _root_.smul_apply]
  rw [he, dir, ((((L.hasFDerivAt (x := x)).const_mul 2).mul_const (L u)).neg).fderiv]
  simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul]
  change -(L u * (2 * L u)) = -(2 * (L u)^2)
  ring

theorem penalty_trace (x u : E) :
    dir u (dir u penalty) x + dir (J u) (dir (J u) penalty) x ≤ -‖u‖^2 := by
  rw [penalty_second,penalty_second,Finset.sum_neg_distrib,Finset.sum_neg_distrib,← neg_add,
    neg_le_neg_iff]
  have h : 0 ≤ ∑ k, 2 * (u k)^2 := Finset.sum_nonneg fun _ _ => by positivity
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => by positivity)
  rw [← Real.sqrt_le_sqrt_iff h, Real.sqrt_sq (norm_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro k
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact (le_mul_of_one_le_left (sq_nonneg _) (show (1:ℝ) ≤ 2 by norm_num)).trans
    (Finset.single_le_sum (f := fun k => 2 * (u k)^2) (fun _ _ => by positivity)
      (Finset.mem_univ k))

theorem second_penalty {s : E → ℝ} (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y) (u : E) :
    dir u (dir u (s + penalty)) x = dir u (dir u s) x + dir u (dir u penalty) x := by
  have hh : dir u (s + penalty) =ᶠ[𝓝 x] dir u s + dir u penalty := by
    filter_upwards [hs] with y hy
    rw [dir,fderiv_add (hy.differentiableAt (by simp))
      (penalty_smooth.differentiable (by simp) y)]
    rfl
  rw [dir,hh.fderiv_eq,fderiv_add ((dir_smooth hs.self_of_nhds u).differentiableAt (by simp))
    ((dir_smooth penalty_smooth.contDiffAt u).differentiableAt (by simp))]
  rfl

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
