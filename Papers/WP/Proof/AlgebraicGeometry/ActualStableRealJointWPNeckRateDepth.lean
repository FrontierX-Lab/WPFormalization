import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRateRadius
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairLimits

/-! Quantitative control of the physical collision moment in an arbitrary smooth metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)


local notation "hr₁" => stable_succ hr

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)



theorem disk_depth {z w c : ℝ} (hz : 0 < z) (hw : 0 < w) (hc : 0 < c)
    (h : z ^ 2 < c ^ 4 * w) :
    Real.exp ((-Real.log (z ^ 2 * w) / (4 * Real.pi)) * Real.pi) * z < c := by
  have hr : 0 < z ^ 2 * w := by positivity
  have hp := Real.pi_pos
  by_contra! he
  have hk := pow_le_pow_left₀ hc.le he 4
  rw [mul_pow, ← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) *
    (-Real.log (z ^ 2 * w) / (4 * Real.pi) * Real.pi) =
      -Real.log (z ^ 2 * w) by push_cast; field_simp,
    Real.exp_neg, Real.exp_log hr, inv_mul_eq_div, le_div_iff₀ hr] at hk
  nlinarith only [hk,mul_lt_mul_of_pos_left h (sq_pos_of_pos hz)]

theorem collision_decay {d S m : ℝ} (hd : 0 < d) (hm : m ≤ 1)
    (hs : S = d / (4 * Real.pi))
    (h : ∀ b : ℝ, b ≤ 1 → (2 * Real.pi / S) ^ 2 / 2 < b → m < b) :
    m * d ^ 2 ≤ 32 * Real.pi ^ 4 := by
  have hp := Real.pi_pos
  have h₀ : m ≤ (2 * Real.pi / S) ^ 2 / 2 := by
    by_contra! hi
    exact (lt_irrefl m) (h m hm hi)
  refine (mul_le_mul_of_nonneg_right h₀ (sq_nonneg d)).trans_eq ?_
  rw [hs]
  field_simp
  ring

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
