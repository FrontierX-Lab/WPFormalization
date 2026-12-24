import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinBand

/-! Control the compact angular pole by a continuous coefficient on each chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

def poleCost (i : J₀) (ε : ℝ) (y : V) :=
  ‖fderiv ℝ ((sectionAt hr t).coord i) y‖ / (2 * Real.pi) +
    ‖(sectionAt hr t).coord i y‖ * ‖K.orbitConnection ε i y‖

theorem pole_cost_continuous (ε : ℝ) (i : J₀) {y : V} (hy : y ∈ (Y₀).chart i) :
    ContinuousAt (K.poleCost i ε) y := by
  have h := ((sectionAt hr t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hy)
  have hc := (K.orbitConnection_smooth ε i).continuousOn.continuousAt
    (((Y₀).chartOpen i).mem_nhds hy)
  exact ((h.continuousAt_fderiv (by simp)).norm.div_const _).add
    (h.continuousAt.norm.mul hc.norm)

theorem pole_cost (ε : ℝ) (i : J₀) {y : V} (hy : y ∈ interior hr i) (u : V) :
    ‖(sectionAt hr t).coord i y‖ * ‖collisionAngular hr t ε i y ![u]‖ ≤
      K.poleCost i ε y * ‖u‖ := by
  have hn := section_nonzero hr t i hy.1 hy.2.2
  rw [collisionAngular,Collision.Weight.angle_apply _ _ hy.1 hn,← K.orbitConnection_apply,
    poleCost,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add,mul_assoc ‖(sectionAt hr t).coord i y‖ ‖K.orbitConnection ε i y‖]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    ((K.orbitConnection ε i y).le_opNorm u) (norm_nonneg _))
  rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),← mul_div_assoc,
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_inv,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_mul]
  exact ContinuousLinearMap.le_opNorm _ _

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
