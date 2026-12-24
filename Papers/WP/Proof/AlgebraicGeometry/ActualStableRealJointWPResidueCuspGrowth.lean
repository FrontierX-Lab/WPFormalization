import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCuspLog

/-! Linear growth of logarithmic cusp lifts in a fundamental sector. -/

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

theorem cuspLog_growth (L : ℝ) (A : ℂ → ℂ) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 1 < C ∧ ∀ v : ℂ, ‖A (Complex.exp v)‖ ≤ M →
      -π ≤ v.im → v.im ≤ π → ‖cuspLog L A v‖ ≤ C * (1 + |v.re|) := by
  let D := ‖(L : ℂ) / p₀‖
  have hD : 0 ≤ D := norm_nonneg _
  refine ⟨2 + D * (1 + π + M), by linarith [show 0 ≤ D * (1 + π + M) by positivity], ?_⟩
  intro v hv hm hp
  rw [show cuspLog L A v = ((L : ℂ) / p₀) * (v + A (Complex.exp v)) by
    rw [cuspLog, div_mul_eq_mul_div], norm_mul]
  have hi := abs_le.mpr (And.intro hm hp)
  have ha := Complex.norm_le_abs_re_add_abs_im v
  calc
    _ ≤ D * (1 + π + M) * (1 + |v.re|) := by
      rw [mul_assoc D]
      apply mul_le_mul_of_nonneg_left _ hD
      nlinarith [norm_add_le v (A (Complex.exp v)), abs_nonneg v.re, Real.pi_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem cuspLog_smooth {A : ℂ → ℂ} {v : ℂ}
    (ha : ContDiffAt ℂ ∞ A (Complex.exp v)) :
    ContDiffAt ℂ ∞ (cuspLog L A) v := by
  exact (contDiffAt_const.mul
    (contDiffAt_id.add (ha.comp v contDiffAt_id.cexp))).div_const _

theorem cusp_read_analytic (B T : SL₂) {a : ℂ → ℂ} {v : ℂ}
    (ha : ContDiffAt ℂ ∞ a v) (hh : 0 < (a v).im) :
    AnalyticAt ℂ (fun z => diskRead B (T • UpperHalfPlane.ofComplex (a z))) v := by
  have ht := (UpperHalfPlane.contMDiffAt_ofComplex hh).comp v ha.contMDiffAt
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℍ => T • w) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ T) (by simp)
  have hd := contMDiffAt_iff_contDiffAt.mp
    ((diskRead_smooth B _).comp v ((hs _).comp v ht))
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((hd.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp) |>.mono
      fun _ hw => hw.differentiableAt (by simp))

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
