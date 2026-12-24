import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCuspGrowth

/-! A full left half-plane in the actual positive cusp. -/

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

theorem exp_tail {p : ℂ → Prop} (hp : ∀ᶠ w in 𝓝[≠] (0 : ℂ), p w) :
    ∃ R : ℝ, ∀ v : ℂ, v.re < R → p (Complex.exp v) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hp)
  refine ⟨Real.log ε, fun v hv => he ?_ (Complex.exp_ne_zero v)⟩
  rw [mem_ball_zero_iff, Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt hε).mp hv

def cuspHeight (L : ℝ) (A : ℂ → ℂ) (v : ℂ) : ℍ :=
  UpperHalfPlane.ofComplex (cuspLog L A v)

theorem cuspHeight_period (L : ℝ) (A : ℂ → ℂ) {v : ℂ}
    (hv : 0 < (cuspLog L A v).im) :
    cuspHeight L A (v + p₀) = L +ᵥ cuspHeight L A v := by
  apply UpperHalfPlane.ext
  rw [cuspHeight,cuspHeight,cuspLog_period,UpperHalfPlane.coe_vadd,
    UpperHalfPlane.ofComplex_apply_of_im_pos hv,
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hv)]
  exact add_comm _ _

theorem cusp_tail {p : ℂ → Prop} (hp : ∀ᶠ w in 𝓝[≠] (0 : ℂ), p w)
    (hq : CuspCoordinate Q 0) (hL : 0 < L) :
    ∃ (A : ℂ → ℂ) (R C : ℝ), 1 < C ∧ ∀ v : ℂ, v.re < R →
      p (Complex.exp v) ∧ ContDiffAt ℂ ∞ (cuspLog L A) v ∧
      1 < (cuspLog L A v).im ∧ qParam L (cuspHeight L A v) = Q (Complex.exp v) ∧
      (-π ≤ v.im → v.im ≤ π → ‖(cuspHeight L A v : ℂ)‖ ≤ C * (1 + |v.re|)) := by
  obtain ⟨A,ha⟩ := cusp_unit hq
  let M := ‖A 0‖ + 1
  obtain ⟨C,hC,hg⟩ := cuspLog_growth L A M (by unfold M; positivity)
  have hm := ha.self_of_nhds.1.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖A 0‖ < M by unfold M; linarith))
  have hh := hq.1.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖Q 0‖ < Real.exp (-2 * π * 1 / L) by
      rw [hq.2.1,norm_zero]; exact Real.exp_pos _))
  obtain ⟨R,hR⟩ := exp_tail (hp.and (eventually_nhdsWithin_of_eventually_nhds
    (ha.and (hm.and hh))))
  refine ⟨A,R,C,hC,fun v hv => ?_⟩
  obtain ⟨h₀,⟨hs,he⟩,hn,ht⟩ := hR v hv
  have eq := (cuspLog_value hL A v).trans he.symm
  have hi := (norm_qParam_lt_iff hL 1 (cuspLog L A v)).mp (by rw [eq]; exact ht)
  have hc : (cuspHeight L A v : ℂ) = cuspLog L A v := by
    rw [cuspHeight, UpperHalfPlane.ofComplex_apply_of_im_pos (zero_lt_one.trans hi)]
  refine ⟨h₀,cuspLog_smooth hs,hi,by rw [hc,eq],fun h₁ h₂ => ?_⟩
  rw [hc]
  exact hg v hn.le h₁ h₂

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
