import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafLogGrowth

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCuspLift

/-! Logarithmic lifts and endpoint estimates at every marked point of the physical fibre. -/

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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄

local notation "V₄" => RealModel (WP.dimension 0 4)
local notation "c₄" => complexify (WP.dimension 0 4)
local notation "J₄" => Hermitian.J (WP.dimension 0 4)
local notation "W₄" => Deck (Subtype.val (actualWPReference 0 4 h₄))
variable {i : Index (families h₄)} {u : RealModel (WP.dimension 0 4)}
local notation "Y" => Pieces.curve (domains h₄) i (c₄ u)
variable [Smooth ((domains h₄).curve i (complexify (WP.dimension 0 4) u)).prestable.projection]
    (flow : MarkedFlow i u) (h : MarkedFlow.Control i flow)
    (hx : complexify (WP.dimension 0 4) u ∈ (domains h₄ i).coordinates.domain)
    (S : Forget.Fibre.System (forget h₄)
      ((domains h₄).curve i (complexify (WP.dimension 0 4) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog fourMetric hx S k
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

open scoped Matrix.Norms.Elementwise MatrixGroups UpperHalfPlane
open Physical.Holonomy.Goldman.Periods.Filling.Developing
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "Jv" s:max => SmoothCurves.rotation (WP.dimension 0 4) s

local notation "P₄" => actualWPPeripheral 0 4 h₄

include hx in
theorem lift_trace_tail (t : Fin 4) (ht : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (b : ℂ → ℂ) (R : ℝ), (∀ v : ℂ, v.re < R →
      AnalyticAt ℂ b v ∧ b v ∈ 𝔻₀ ∧
      flow.projection (b v) = parametrization h₄ (S.disk k) (Complex.exp v) ∧
      b (v + 2 * (π : ℂ) * Complex.I) = flow.deck ((P₄).generator t) (b v)) ∧
      ∀ s : V₄, ∃ C : ℝ, 0 < C ∧ ∃ R' : ℝ, ∀ v : ℂ, v.re < R' → -π ≤ v.im → v.im ≤ π →
        ∀ d : ℂ, ‖d‖ ≤ 1 → ‖fderiv ℝ (flow.Z h s ∘ b) v d‖ ≤
          C * (1 + |v.re|) ^ 3 * Real.exp v.re := by
  obtain ⟨b, T, τ, R, H, hH, hτ⟩ := flow.cusp_lift (S.disk k) t ht
  refine ⟨b, R, ?_, ?_⟩
  · intro v hv
    obtain ⟨ha, hb, hp, he, _⟩ := hτ v hv
    exact ⟨ha, hb, hp, he⟩
  refine lift_trace_growth flow h hx S k t ht b τ T R H (zero_lt_one.trans hH) ?_ ?_
  · intro v hv
    obtain ⟨ha, hb, hp, _, he, _⟩ := hτ v hv
    exact ⟨ha, hb, hp, he⟩
  exact fun v hv => (hτ v hv).2.2.2.2.2

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
