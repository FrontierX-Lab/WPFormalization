import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSymbol
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPeriods

/-! Pull the actual scalar potential into complex coordinates and read its Levi form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville


variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem pulled_dir (A : E ≃L[ℝ] H) (c : ℝ) {f : H → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (A x)) (v : E) :
    dir v (fun y => c * f (A y)) x = c * dir (A v) f (A x) := by
  have he := (hf.hasFDerivAt.comp x (A.hasFDerivAt (x := x))).const_mul c
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) he.fderiv

theorem pulled_twice (A : E ≃L[ℝ] H) (c : ℝ) {f : H → ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 (A x), ContDiffAt ℝ ∞ f y) (u v : E) :
    dir u (dir v (fun y => c * f (A y))) x =
      c * dir (A u) (dir (A v) f) (A x) := by
  have he : dir v (fun y => c * f (A y)) =ᶠ[𝓝 x] fun y => c * dir (A v) f (A y) := by
    filter_upwards [(A.continuous.tendsto x).eventually hf] with y hy
    exact pulled_dir A c (hy.differentiableAt (by simp)) v
  have hd : ContDiffAt ℝ ∞ (dir (A v) f) (A x) :=
    (hf.self_of_nhds.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
  exact (congrArg (fun L : E →L[ℝ] ℝ => L u) he.fderiv_eq).trans
    (pulled_dir A c (hd.differentiableAt (by simp)) u)

variable {hr} {L : Fin n → ℝ} (N : Scalar hr L) (i : Index (families hr))

def weight (p : Model d₀) := (2 * π ^ 2)⁻¹ * N.value i ((complexify d₀).symm p)

theorem weight_smooth {x : V} (hx : x ∈ smoothOpen hr i) :
    ContDiffAt ℝ ∞ (weight N i) (complexify d₀ x) := by
  have hn : ContDiffAt ℝ ∞ (N.value i) ((complexify d₀).symm (complexify d₀ x)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact N.smooth i x hx
  exact contDiffAt_const.mul (hn.comp _ (complexify d₀).symm.contDiff.contDiffAt)

theorem weight_hessian {x : V} (hx : x ∈ smoothOpen hr i) (u v : V) :
    2 * π ^ 2 * hessian (Hermitian.J d₀) (weight N i)
      (complexify d₀ u) (complexify d₀ v) (complexify d₀ x) = N.levi i x u v := by
  have hn : ∀ᶠ y in 𝓝 ((complexify d₀).symm (complexify d₀ x)),
      ContDiffAt ℝ ∞ (N.value i) y := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ((smooth_open hr i).eventually_mem hx).mono (N.smooth i)
  unfold weight
  rw [hessian,pulled_twice (complexify d₀).symm _ hn,pulled_twice (complexify d₀).symm _ hn]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  change 2 * π ^ 2 * ((4 * π)⁻¹ *
    ((2 * π ^ 2)⁻¹ * dir u (dir (rotation d₀ v) (N.value i)) x -
     (2 * π ^ 2)⁻¹ * dir v (dir (rotation d₀ u) (N.value i)) x)) =
       hessian (rotation d₀) (N.value i) u v x
  rw [hessian]
  field_simp

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
