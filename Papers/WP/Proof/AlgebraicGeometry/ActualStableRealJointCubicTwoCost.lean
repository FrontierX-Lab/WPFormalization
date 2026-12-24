import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderDomination
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxSum

/-! Scale estimates for the first derivative on the slow collar and the third on the fast collar. -/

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

open Physical.Weak

theorem slow_profile (k : ℕ) (hk : k ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s x : ℝ), 0 < s → s ≤ 1 →
      ‖iteratedDeriv k (rise s) x‖ * s ≤ A := by
  interval_cases k
  · refine ⟨1,zero_le_one,?_⟩
    intro s x hs hs'
    rw [iteratedDeriv_zero,rise,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left hs.le (Real.smoothTransition.le_one _)).trans hs'
  obtain ⟨A,hA,ha⟩ := order_rise_cost 1
  refine ⟨2*A,by positivity,?_⟩
  intro s x hs _
  by_cases h : x ∈ Ioo (s / 2) (3 * s)
  · have ht := ha s x hs h
    rw [pow_one] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left h.1.le
      (norm_nonneg (iteratedDeriv 1 (rise s) x))]
  rw [order_rise_off hs h 0,norm_zero,zero_mul]
  positivity

theorem pair_cost (k : ℕ) (hk : k ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s x m t : ℝ), 0 < s → s ≤ 1 →
      m ∈ Ioo (s ^ 2 / 2) (3 * s ^ 2) → 0 ≤ t →
        ‖iteratedDeriv k (rise s) x‖ *
        (‖iteratedDeriv 3 (rise (s ^ 2)) m‖ * (m ^ 4 * t)) ≤ s * (A * t) := by
  obtain ⟨A,hA,ha⟩ := slow_profile k hk
  obtain ⟨B,hB,hb⟩ := order_rise_cost 3
  refine ⟨A * B * 3,by positivity,?_⟩
  intro s x m t hs hs' hm ht
  let u := ‖iteratedDeriv k (rise s) x‖
  let v := ‖iteratedDeriv 3 (rise (s ^ 2)) m‖
  have h₀ : 0 < m := (by positivity : 0 < s^2 / 2).trans hm.1
  calc
    _ = u * (v * m ^ 3) * m * t := by unfold u v; ring
    _ ≤ u * B * (3 * s ^ 2) * t := by
      gcongr
      · exact hb _ _ (by positivity) hm
      · exact hm.2.le
    _ = (u * s) * (s * (B * 3 * t)) := by ring
    _ ≤ A * (s * (B * 3 * t)) := mul_le_mul_of_nonneg_right (ha s x hs hs') (by positivity)
    _ = _ := by ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
