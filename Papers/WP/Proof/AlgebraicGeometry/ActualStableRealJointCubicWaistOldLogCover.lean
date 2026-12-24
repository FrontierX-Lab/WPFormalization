import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldMonodromy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLog

/-! A punctured chart and the integer jump of an arbitrary logarithmic lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem waist_log_cover {r : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) r)
    {f : ℂ → FilledPoint Γ}
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, ContinuousAt f w)
    (ho : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ a → f w ∈ range (oldPoint Γ))
    {P : ℝ → ℍ} (hc : Continuous P) {X B : ℝ → ℂ} (hb : Continuous B)
    (hB : ∀ s, Complex.exp (B s) = X s - a)
    (he : ∀ s, X s ∈ closedBall (0 : ℂ) r ∧ f (X s) = oldPoint Γ (π₀ (P s))) :
    ∃ b : Γ, ∀ s t : ℝ, ∀ n : ℕ, B t = B s + (n : ℂ) * Ω →
      P t = ((b ^ n : Γ) : SL₂) • P s := by
  have hr := pos_of_mem_ball ha
  let C (w : ℂ) : ℂ := (r / max r ‖w‖) • w
  have hp (w : ℂ) : 0 < max r ‖w‖ := hr.trans_le (le_max_left _ _)
  have hC : Continuous C := (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (hp z).ne')).smul continuous_id
  have hn (w : ℂ) : ‖C w‖ = r / max r ‖w‖ * ‖w‖ := by
    rw [show C w = _ from rfl,norm_smul,Real.norm_of_nonneg (div_pos hr (hp w)).le]
  have hj {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) : C w = w := by
    have h : ‖w‖ ≤ r := by simpa using hw
    simp [C,max_eq_left h,hr.ne']
  have hs {w : ℂ} (hw : w ∉ closedBall (0 : ℂ) r) : ‖C w‖ = r := by
    have h : r < ‖w‖ := by simpa using hw
    rw [hn,max_eq_right h.le,div_mul_cancel₀ _ (hr.trans h).ne']
  have hu (w : ℂ) : C w ∈ closedBall (0 : ℂ) r := by
    by_cases h : w ∈ closedBall (0 : ℂ) r
    · rwa [hj h]
    rw [mem_closedBall,dist_zero_right,hs h]
  let D (v : ℂ) := C (Complex.exp v + a)
  have hD : Continuous D := hC.comp (Complex.continuous_exp.add continuous_const)
  have hJ (v) : D v ∈ closedBall (0 : ℂ) r := hu _
  have hN (v) : D v ≠ a := by
    by_cases h : Complex.exp v + a ∈ closedBall (0 : ℂ) r
    · rw [show D v = _ from hj h]
      simp
    intro he'
    have hu' : ‖D v‖ = r := hs h
    rw [he'] at hu'
    exact (show ‖a‖ < r by simpa using ha).ne hu'
  refine waist_log_monodromy Γ (F := f ∘ D)
    (continuous_iff_continuousAt.mpr fun v => (hf _ (hJ v)).comp hD.continuousAt)
    (fun v => ho _ (hJ v) (hN v)) ?_ hc hb ?_
  · intro v
    simp only [Function.comp_apply,D,Complex.exp_periodic v]
  intro s
  rw [Function.comp_apply,show D (B s) = X s by
    unfold D; rw [hB,sub_add_cancel,hj (he s).1]]
  exact (he s).2

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
