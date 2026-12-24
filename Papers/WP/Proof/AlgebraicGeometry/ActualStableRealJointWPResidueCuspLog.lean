import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFill
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPChartDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedDeck

/-! Logarithmic lift of a genuine cusp parameter with positive winding. -/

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

open Physical.Liouville Function.Periodic
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
variable {Q : ℂ → ℂ} {L : ℝ}

theorem cusp_unit (h : CuspCoordinate Q 0) :
    ∃ A : ℂ → ℂ, ∀ᶠ w in 𝓝 (0 : ℂ),
      ContDiffAt ℂ ∞ A w ∧ Q w = w * Complex.exp (A w) := by
  have ha := Physical.Boundary.slope_holomorphic h.1
  obtain ⟨l,hl⟩ := log_branch (show dslope Q 0 0 ≠ 0 by rw [dslope_same]; exact h.2.2)
  refine ⟨l ∘ dslope Q 0, ?_⟩
  filter_upwards [ha.continuousAt.eventually hl, ha.eventually_analyticAt] with w hw hd
  refine ⟨hw.1.comp w hd.contDiffAt, ?_⟩
  have he := sub_smul_dslope Q 0 w
  rw [h.2.1, sub_zero, sub_zero, smul_eq_mul] at he
  rw [Function.comp_apply, hw.2, he]

def cuspLog (L : ℝ) (A : ℂ → ℂ) (v : ℂ) : ℂ :=
  L * (v + A (Complex.exp v)) / (2 * (π : ℂ) * Complex.I)

theorem cuspLog_period (L : ℝ) (A : ℂ → ℂ) (v : ℂ) :
    cuspLog L A (v + p₀) = cuspLog L A v + L := by
  rw [cuspLog,cuspLog,Complex.exp_periodic v]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem cuspLog_value (hL : 0 < L) (A : ℂ → ℂ) (v : ℂ) :
    qParam L (cuspLog L A v) = Complex.exp v * Complex.exp (A (Complex.exp v)) := by
  rw [qParam,cuspLog,← Complex.exp_add]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
