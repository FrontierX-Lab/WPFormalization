import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailReal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailTransfer

/-! The logarithmic pole of the other angular form cancels in every vertical direction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "W" => Model d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₂" => source h₁
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁
local notation "U" i:max => LocalChart.domain (FramedChart.coordinates (Q₂ i))
local notation "τ" => swapFresh n
variable {i j : Index (families (stable_succ (stable_succ hr)))}

open Drop.MeasuredCut Physical Physical.SmoothCurves WP.External WP.External.TopPairing
open OpenSmoothChartArrows

set_option maxHeartbeats 2400000 in
-- Simplify the logarithmic derivative in one fixed representative, then transfer its bound.
theorem tail_angle_bound {x : V₂} (hx : x ∈ (Y₂).chart i) (t u : Fin n) {a : ℝ}
    (L : MeasuredCut h₁ u.succ a) (ε : ℝ) (hz : (sectionAt h₁ t.succ).coord i x = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, y ∈ interior h₁ i →
      ∀ (j : J₂) (ψ : V₂ → V₂), PairPath (hr := h₁) τ i j ψ y →
        ∀ v, fderiv ℝ ((F).chartMap i) y v = 0 →
          ‖collisionAngular h₁ u.succ ε j (ψ y) ![fderiv ℝ ψ y v]‖ ≤ B * ‖v‖ := by
  obtain ⟨k,φ,G,hG,hφ⟩ := tail_real_division hr hx t u hz
  have hp := hφ.self_of_nhds.1
  let p := (sectionAt h₁ t.succ).coord i
  let C := fun y => ‖fderiv ℝ p y‖ * ‖G y‖ / (2 * Real.pi) +
    ‖L.orbitConnection ε k (φ y)‖ * ‖fderiv ℝ φ y‖
  have ha := ((sectionAt h₁ t.succ).smooth i).contDiffAt (((Y₂).chartOpen i).mem_nhds hx)
  have hb := (L.orbitConnection_smooth ε k).continuousOn.continuousAt
    (((Y₂).chartOpen k).mem_nhds hp.2.1)
  have hc : ContinuousAt C x :=
    (((ha.continuousAt_fderiv (by simp)).norm.mul hG.norm).div_const _).add
      ((hb.comp hp.1.continuousAt).norm.mul (hp.1.continuousAt_fderiv (by simp)).norm)
  have ht : C x < |C x| + 1 := (le_abs_self (C x)).trans_lt (lt_add_one _)
  refine ⟨|C x| + 1, by positivity, ?_⟩
  filter_upwards [hφ,hc.eventually (gt_mem_nhds ht)] with y hφ' hC hy j ψ hψ v hv
  rw [← tail_angle_change hr hy hφ'.1 hψ u ε v]
  have hk := pair_interior hφ'.1 hy
  have hn := section_nonzero h₁ u.succ _ hk.1 hk.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC.le (norm_nonneg _))
  rw [collisionAngular,Collision.Weight.angle_apply _ _ hk.1 hn,← L.orbitConnection_apply,
    hφ'.2 v hv,inv_mul_cancel_left₀ hn]
  refine (norm_sub_le _ _).trans ?_
  unfold C
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul,mul_right_comm ‖fderiv ℝ p y‖]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ p y).le_opNorm v) (norm_nonneg _)
  rw [mul_assoc]
  exact ((L.orbitConnection ε k (φ y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ φ y).le_opNorm v) (norm_nonneg _))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
