import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistRate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinPole

/-! Exponential control of the angular form in any local chart, including the divisor. -/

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
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "hr₁" => stable_succ hr
local notation "Y₀" => realDiagram S₀
local notation "J₀" => Index (families hr₁)


local notation "A₀" => (8 * Real.pi ^ 2)
local notation "L₀" i:max y:max => Real.sqrt (2 * K.moment i y)

theorem cross_inverse (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, y ∈ interior hr i →
      ‖(sectionAt hr t).coord i y‖⁻¹ ≤ C * Real.exp (A₀ / L₀ i y) := by
  by_cases hz : (sectionAt hr t).coord i x = 0
  · have h := K.marking_rate (i := i) hx hz (by norm_num : (0 : ℝ) < 1 / 4)
      (D := (sectionAt hr t).coord i) (u := fun _ => 1) continuousAt_const one_ne_zero
      (Eventually.of_forall fun _ => (mul_one _).symm)
    refine ⟨1,one_pos,?_⟩
    filter_upwards [h] with y hy hi
    have hm := K.moment_pos i hi
    have hL : 0 < L₀ i y := by positivity
    have hl := hy hi (L₀ i y) hL (by rw [Real.sq_sqrt (by positivity)]; ring)
    norm_num only [show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_div] at hl
    rw [one_mul,← Real.log_le_iff_le_exp
      (inv_pos.mpr (norm_pos_iff.mpr (section_nonzero hr t i hi.1 hi.2.2)))]
    exact (le_div_iff₀' hL).mpr hl
  let C := ‖(sectionAt hr t).coord i x‖⁻¹ + 1
  have hc : 0 < C := by unfold C; positivity
  have hu := ((sectionAt hr t).smooth i).continuousOn.continuousAt
    (((Y₀).chartOpen i).mem_nhds hx)
  have hv := hu.norm.inv₀ (norm_ne_zero_iff.mpr hz)
  refine ⟨C,hc,?_⟩
  filter_upwards [hv.eventually (gt_mem_nhds (lt_add_one _))] with y hy _
  exact hy.le.trans (le_mul_of_one_le_right hc.le (Real.one_le_exp (by positivity)))

theorem cross_pole (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, y ∈ interior hr i → ∀ v : V,
      ‖collisionAngular hr t ε i y ![v]‖ ≤ C * Real.exp (A₀ / L₀ i y) * ‖v‖ := by
  obtain ⟨C,hC,hu⟩ := K.cross_inverse i hx
  let B := |K.poleCost i ε x| + 1
  have hb : K.poleCost i ε x < B := (le_abs_self _).trans_lt (lt_add_one _)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨C * B,by positivity,?_⟩
  filter_upwards [hu,(K.pole_cost_continuous ε i hx).eventually (gt_mem_nhds hb)] with y hy hz
  intro hi v
  have hn := norm_ne_zero_iff.mpr (section_nonzero hr t i hi.1 hi.2.2)
  calc
    _ = ‖(sectionAt hr t).coord i y‖⁻¹ *
        (‖(sectionAt hr t).coord i y‖ * ‖collisionAngular hr t ε i y ![v]‖) :=
      (inv_mul_cancel_left₀ hn _).symm
    _ ≤ C * Real.exp (A₀ / L₀ i y) * (B * ‖v‖) :=
      mul_le_mul (hy hi) ((K.pole_cost ε i hi v).trans
        (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))) (by positivity) (by positivity)
    _ = _ := by ring

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
