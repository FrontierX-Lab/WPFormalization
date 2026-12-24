import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeightBend

/-! Common-scale bounds for one differentiated factor and the active cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

theorem many_bend_cost (k J : ℕ) {s x b v D B : ℝ} (hs : 0 < s)
    (hB : 0 ≤ B)
    (hb : ‖b‖ * s ^ (J + 1) ≤ D) (hv : ‖v‖ ≤ s ^ (k + J + 2) * B) :
    ‖iteratedDeriv k (rise s) x * (b * v)‖ ≤ s * ((high_profile k).choose * D * B) := by
  have hh := (high_profile k).choose_spec
  rw [norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (norm_nonneg _)).trans ?_
  calc
    _ = s * ((‖iteratedDeriv k (rise s) x‖ * s ^ k) * (‖b‖ * s ^ (J + 1)) * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul (hh.2 s x hs) hb (by positivity) hh.1) hB) hs.le

theorem many_rise_left {s x : ℝ} (hs : 0 < s) (hx : x ≤ s / 2) (k : ℕ) :
    iteratedDeriv k (rise s) x = 0 := by
  cases k with
  | zero =>
    rw [iteratedDeriv_zero,rise_left hs (by linarith)]
  | succ k => exact order_rise_off hs (fun h => hx.not_gt h.1) k

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
