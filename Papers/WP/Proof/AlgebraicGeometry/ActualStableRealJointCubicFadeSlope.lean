import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMass

/-! Differentiate the moment density using a test supported inside the physical strip. -/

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

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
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

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

local notation "C" => Fin (Exists.choose (finite hr))

theorem rise_first_smooth (s : ℝ) : ContDiff ℝ 1 (deriv (rise s)) := by
  have h : ContDiff ℝ (1 + 1) (rise s) :=
    (Real.smoothTransition.contDiff (n := 1 + 1)).comp
      ((contDiff_id.div_const s).sub contDiff_const)
  exact (contDiff_succ_iff_deriv.mp h).2.2

theorem rise_second_off {s x : ℝ} (hs : 0 < s) (hx : x ∉ Set.Ioo (s / 2) (3 * s)) :
    deriv (deriv (rise s)) x = 0 := by
  have h : deriv (rise s) =ᶠ[𝓝 x] fun _ => 0 := by
    rcases le_or_gt x (s / 2) with h|h
    · filter_upwards [gt_mem_nhds (h.trans_lt (half_lt_self hs))] with z hz
      exact rise_first hs hz.le
    have hh : 2 * s < x := lt_of_lt_of_le (by linarith : 2 * s < 3 * s)
      (le_of_not_gt (fun h' => hx ⟨h,h'⟩))
    filter_upwards [lt_mem_nhds hh] with z hz
    exact rise_last hs hz.le
  rw [h.deriv_eq,deriv_const']

theorem base_slope (j : ℕ) (x : ℝ) :
    HasDerivAt (baseWeight j) (2 * translateWeight j x) x := by
  have h := ((hasDerivAt_id' x).pow j).const_mul ((j : ℝ) + 1)
  convert h using 1
  · rfl
  unfold translateWeight
  ring

theorem slope_integral {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (∫ x, deriv (deriv (rise s)) x * baseWeight j x) =
      -2 * ∫ x, deriv (rise s) x * translateWeight j x := by
  have h := rise_first_smooth s
  have h' := h.continuous_deriv le_rfl
  have hb := translate_continuous j
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := s / 2) (b := 3 * s) (fun x _ => (h.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => base_slope j x)
    (h'.intervalIntegrable _ _) ((continuous_const.mul hb).intervalIntegrable _ _)
  have h₁ : (∫ x in s / 2..3 * s, deriv (deriv (rise s)) x * baseWeight j x) =
      ∫ x, deriv (deriv (rise s)) x * baseWeight j x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hmem : x ∈ Set.Ioo (s / 2) (3 * s) := by
      by_contra hn
      exact left_ne_zero_of_mul hx (rise_second_off hs hn)
    exact ⟨hmem.1,hmem.2.le⟩
  have h₂ : (∫ x in s / 2..3 * s, deriv (rise s) x * translateWeight j x) =
      ∫ x, deriv (rise s) x * translateWeight j x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hn : deriv (rise s) x ≠ 0 := left_ne_zero_of_mul hx
    exact ⟨(half_lt_self hs).trans (lt_of_not_ge fun he => hn (rise_first hs he)),
      le_of_not_gt (fun he => hn (rise_last hs (by linarith)))⟩
  rw [rise_first hs (half_lt_self hs).le,rise_last hs (by linarith : 2 * s ≤ 3 * s),h₁] at e
  simp_rw [mul_left_comm _ (2 : ℝ)] at e
  rw [intervalIntegral.integral_const_mul,h₂] at e
  linarith only [e]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
