import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDiskParameter

/-! Quantitative control of the trace current in a parabolic half-plane. -/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {hr : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains hr).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface hr (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := hr) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains hr) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains hr).family i).family.prestable.curve}
  {t : Point ((domains hr).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains hr).family i).family.prestable.curve}
  {t' : Point ((domains hr).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)
open Drop Drop.Several
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g n) v

theorem MarkedFlow.Z_model (h : MarkedFlow.Control hr i flow) (T : SL₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : V) (b : ℂ → ℂ) (z : ℂ) (τ : ℍ) (M : ℝ),
      AnalyticAt ℂ b z → b z ∈ 𝔻₀ → diskLift flow.b.toSL2R (b z) = T • τ → 1 ≤ τ.im →
      0 ≤ M → traceWedge (fderiv ℝ (flow.Z h v ∘ b) z)
        (fderiv ℝ (flow.Z h (Jv v) ∘ b) z) ≤ M ^ 2 →
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖fderiv ℝ (flow.Z h v ∘ b) z w‖ ≤
        C * (1 + ‖(τ : ℂ)‖) ^ 2 * M := by
  obtain ⟨A, hA⟩ := flow.branch_centre
  obtain ⟨C, hc, hm⟩ := model_growth (A * T)
  refine ⟨C, hc, ?_⟩
  intro v b z τ M hb hz ht hτ hM hw w h₁
  obtain ⟨t,_,_,r,hk,hr',he⟩ := flow.disk_parameter h hb hz
  let g := flow.branch r
  have hg : ∀ᶠ q in 𝓝 (c₀ x, t z), RegularMap g q := hr'.2
  have hj : c₀ (Jv v) = Jₙ (c₀ v) := complex_rotation v
  rw [(he v).fderiv_eq, (he (Jv v)).fderiv_eq, hj] at hw
  have h₂ : ‖deformation Jₙ (poincareLog g) (c₀ v) (c₀ x, t z) (fderiv ℝ t z w)‖ ≤ M := by
    apply le_of_sq_le_sq _ hM
    refine (Drop.Several.regular_size hk hg _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁))
  obtain ⟨θ, hθ⟩ := marked_frame_derivative Jₙ hg (c₀ v)
  obtain ⟨_, hs⟩ := marked_current Jₙ hg
  have ha : g (c₀ x, t z) = (↑((A * T) • τ) : ℂ) := by
    rw [mul_smul, ← ht]
    exact hA hr'
  rw [(he v).fderiv_eq, fderiv_comp z ((hs (c₀ v)).2.1.differentiableAt (by simp))
    (hk.differentiableAt.restrictScalars ℝ), ContinuousLinearMap.comp_apply, hθ, ha]
  exact (hm τ hτ θ _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))



end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
