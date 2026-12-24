import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedBranchTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafQuadraticSize
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedModelGrowth

/-! Frame growth converts the diagonal pairing into a pointwise developing estimate. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable {i : Index (families h₄)}
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

open Drop
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension 0 4) v

theorem MarkedFlow.Z_model (h : MarkedFlow.Control i flow) (T : SL₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : V) (b : ℂ → ℂ) (z : ℂ) (τ : ℍ) (M : ℝ),
      AnalyticAt ℂ b z → b z ∈ 𝔻₀ → diskLift flow.b.toSL2R (b z) = T • τ → 1 ≤ τ.im →
      0 ≤ M → traceWedge (fderiv ℝ (flow.Z h v ∘ b) z)
        (fderiv ℝ (flow.Z h (Jv v) ∘ b) z) ≤ M ^ 2 →
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖fderiv ℝ (flow.Z h v ∘ b) z w‖ ≤
        C * (1 + ‖(τ : ℂ)‖) ^ 2 * M := by
  obtain ⟨A, hA⟩ := flow.branch_centre h
  obtain ⟨C, hc, hm⟩ := model_growth (A * T)
  refine ⟨C, hc, ?_⟩
  intro v b z τ M hb hz ht hτ hM hw w h₁
  obtain ⟨r, hr⟩ := flow.branches h hz
  let t := flow.affineDisk ∘ b
  let g := flow.branch r
  have hk : AnalyticAt ℂ t z := (flow.affine_regular hz).1.comp hb
  have hg : ∀ᶠ q in 𝓝 (c₀ x, t z), RegularMap g q := hr.self_of_nhds.2.2.mono fun _ hy => hy.1
  have he (s) : flow.Z h s ∘ b =ᶠ[𝓝 z] markedCurrent J₄ g (c₀ x) (c₀ s) ∘ t :=
    (flow.Z_near h s hz hr).comp_tendsto hb.continuousAt.tendsto
  have hj : c₀ (Jv v) = J₄ (c₀ v) := complex_rotation v
  rw [(he v).fderiv_eq, (he (Jv v)).fderiv_eq, hj] at hw
  have h₂ : ‖deformation J₄ (poincareLog g) (c₀ v) (c₀ x, t z) (fderiv ℝ t z w)‖ ≤ M := by
    apply le_of_sq_le_sq _ hM
    refine (regular_size hk hg _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁))
  obtain ⟨θ, hθ⟩ := marked_frame_derivative J₄ hg (c₀ v)
  obtain ⟨_, hs⟩ := marked_current J₄ hg
  have ha : g (c₀ x, t z) = (↑((A * T) • τ) : ℂ) := by
    rw [mul_smul, ← ht]
    exact hA hr.self_of_nhds
  rw [(he v).fderiv_eq, fderiv_comp z ((hs (c₀ v)).2.1.differentiableAt (by simp))
    (hk.differentiableAt.restrictScalars ℝ), ContinuousLinearMap.comp_apply, hθ, ha]
  exact (hm τ hτ θ _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
