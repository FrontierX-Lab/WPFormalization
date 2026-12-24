import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinPole

/-! Cancel the polar growth in the curvature contraction of the comparison field. -/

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

local notation "c₀" => complexify d₀
local notation "j₀" b:max => Projection.onIndex (forget hr) (i₀ b)

include K in
theorem spin_regular (ε : ℝ) (l : b₀) {b : V} (hb : b ∈ (Y₀).chart (i₀ l))
    (hz : (sectionAt hr t).coord (i₀ l) b = 0)
    (hs : _root_.AlgebraicGeometry.Smooth
      (Pieces.curve (domains hr) (j₀ l)
        ((forget hr).onChart (i₀ l) ((c₀) b))).prestable.projection) :
    ∃ (Y : V → V) (C : ℝ), 0 ≤ C ∧ ∀ᶠ y in 𝓝 b,
      let i := i₀ l
      let z := (sectionAt hr t).coord i y
      let β := collisionAngular hr t ε i y
      y ∈ interior hr i →
        fderiv ℝ ((forget hr).chartMap i) y (Y y) = 0 ∧
        ‖Y y‖ ≤ C * ‖z‖ ∧ ‖β ![Y y] - 1‖ ≤ C * ‖z‖ ∧
        ∀ u v : V, ‖β ![u] * capSlot (-(localized hr t ε).curvature.val i y) (Y y) v‖ ≤
          C * ‖u‖ * ‖v‖ := by
  let i := i₀ l
  let T := (localized hr t ε).curvature.val i
  obtain ⟨Y,D,hD,he⟩ := K.spin_local ε l hb hz hs
  let c := fun y => ‖T y‖ * D * K.poleCost i ε y
  have hc : ContinuousAt c b := by
    have hT : ContinuousAt T b := ((localized hr t ε).curvature.property.1 i).continuousOn
      |>.continuousAt (((Y₀).chartOpen i).mem_nhds hb)
    exact (hT.norm.mul_const D).mul (K.pole_cost_continuous ε i hb)
  let C := max D (c b + 1)
  have hc' : c b < C := lt_of_lt_of_le (by linarith : c b < c b + 1) (le_max_right _ _)
  have hdc : D ≤ C := le_max_left _ _
  refine ⟨Y,C,hD.trans hdc,?_⟩
  filter_upwards [he,hc.eventually (gt_mem_nhds hc')] with y hy hcy
  intro j z β hi
  obtain ⟨hf,hv,hd,_⟩ := hy hi
  have hu := mul_le_mul_of_nonneg_right hdc (norm_nonneg z)
  refine ⟨hf,hv.trans hu,hd.trans hu,fun u v => ?_⟩
  have hE := (-T y).le_opNorm ![Y y,v]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,norm_neg] at hE
  have hp := K.pole_cost ε i hi u
  rw [norm_mul,cap_slot_apply]
  calc
    _ ≤ ‖β ![u]‖ * (‖T y‖ * (D * ‖z‖ * ‖v‖)) := by
      refine mul_le_mul_of_nonneg_left (hE.trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
        (norm_nonneg _)
    _ = ‖T y‖ * D * (‖z‖ * ‖β ![u]‖) * ‖v‖ := by ring
    _ ≤ ‖T y‖ * D * (K.poleCost i ε y * ‖u‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _)
    _ = c y * ‖u‖ * ‖v‖ := by unfold c; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcy.le (norm_nonneg _)) (norm_nonneg _)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
