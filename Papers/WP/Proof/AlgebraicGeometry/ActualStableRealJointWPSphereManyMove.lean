import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyCurrent

/-! Regularity of a holomorphic change of the fibre coordinate over any model. -/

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

namespace Many

variable {n : ℕ} {hₙ : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable {i : Index (families hₙ)}
local notation "Y₀" u:max => Pieces.curve (domains hₙ) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n hₙ
local notation "Pₙ" => actualWPPeripheral 0 n hₙ
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension 0 n)}
    [Smooth ((domains hₙ).curve i (complexify (WP.dimension 0 n) x)).prestable.projection]
    (flow : MarkedFlow hₙ i x)
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension 0 n)


variable {m : ℕ}
local notation "B" => Model m × ℂ
def leafMove (b : B → ℂ) (p : B) : B := (p.1, b p)

theorem leafMove_regular {p : B} {b g : B → ℂ} (hb : AnalyticAt ℂ b p)
    (hn : deriv (fibreMap b p) p.2 ≠ 0) (hg : RegularMap g (leafMove b p)) :
    RegularMap (g ∘ leafMove b) p ∧ poincareLog (g ∘ leafMove b) p =
      poincareLog g (leafMove b p) + Real.log (Complex.normSq (deriv (fibreMap b p) p.2)) := by
  have hd : AnalyticAt ℂ (fibreMap b p) p.2 := hb.comp (analyticAt_const.prod analyticAt_id)
  have hh : AnalyticAt ℂ (leafMove b) p := analyticAt_fst.prod hb
  have he : fibreMap (g ∘ leafMove b) p = fibreMap g (leafMove b p) ∘ fibreMap b p := rfl
  have hr : RegularMap (g ∘ leafMove b) p := by
    refine ⟨hg.1.comp p (hh.contDiffAt.restrict_scalars ℝ), hg.2.1,
      ?_, ?_⟩
    · rw [he]
      exact hg.2.2.1.comp (f := fibreMap b p) p.2 hd.differentiableAt
    rw [he, deriv_comp p.2 (h := fibreMap b p) hg.2.2.1 hd.differentiableAt]
    exact mul_ne_zero hg.2.2.2 hn
  refine ⟨hr, ?_⟩
  rw [← Reflection.fibreLog_regular hr, ← Reflection.fibreLog_regular hg,
    Reflection.fibreLog, Reflection.fibreLog, branchLog, branchLog, he,
    deriv_comp p.2 (h := fibreMap b p) hg.2.2.1 hd.differentiableAt, Complex.normSq_mul]
  have hm : 0 < (fibreMap g (leafMove b p) (leafMove b p).2).im := hg.2.1
  have hv := Complex.normSq_pos.mpr hg.2.2.2
  have hv' : 2 * (fibreMap g (leafMove b p) (leafMove b p).2).im ^ 2 ≠ 0 := by positivity
  rw [← Real.log_mul (div_ne_zero hv.ne' hv') (Complex.normSq_pos.mpr hn).ne',
    div_mul_eq_mul_div]
  rfl

theorem leafMove_near {p : B} {b : B → ℂ} (hb : AnalyticAt ℂ b p)
    (hn : deriv (fibreMap b p) p.2 ≠ 0) :
    ∀ᶠ q in 𝓝 p, AnalyticAt ℂ b q ∧ deriv (fibreMap b q) q.2 ≠ 0 := by
  let a := fun q : B => fderiv ℂ b q (0, 1)
  have ha : AnalyticAt ℂ a p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : B)).analyticAt _).comp hb.fderiv
  have he (q : B) (hq : AnalyticAt ℂ b q) : deriv (fibreMap b q) q.2 = a q := by
    have hh : HasDerivAt (fun w => (q.1, w)) ((0, 1) : B) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hh).deriv
  rw [he p hb] at hn
  filter_upwards [hb.eventually_analyticAt, ha.continuousAt.eventually_ne hn] with q hq hh
  exact ⟨hq, (he q hq).trans_ne hh⟩



end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
