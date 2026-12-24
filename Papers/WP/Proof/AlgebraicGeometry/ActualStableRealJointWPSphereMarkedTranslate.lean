import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCups
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyCurrent

/-! Holomorphic branches on all marked translates of the moving disk. -/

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

def MarkedFlow.plane := movingUpper flow.F flow.b flow.U

def MarkedFlow.wordPlane (a : W₄) (p : Y × ℂ) : ℂ :=
  flow.U ((c₀).symm p.1) ((a : PSL2) • flow.F.symm (diskLift flow.b.toSL2R p.2))

theorem MarkedFlow.word_mobius (a : W₄) (p : ℂ) :
    ∀ᶠ y in 𝓝 (c₀ x, p), ∃ A : SL₂, proj A = (flow.f ((c₀).symm y.1)).val.hom a ∧
      fibreMap (flow.wordPlane a) y =ᶠ[𝓝 y.2] mobiusComplex A ∘ fibreMap flow.plane y := by
  have ht : Tendsto (fun y : Y × ℂ => (c₀).symm y.1) (𝓝 (c₀ x, p)) (𝓝 x) := by
    simpa [Function.comp_def] using
      ((c₀).symm.continuous.comp continuous_fst).tendsto (c₀ x, p)
  filter_upwards [ht.eventually flow.equiv] with y hy
  obtain ⟨A, ha⟩ := QuotientGroup.mk_surjective ((flow.f ((c₀).symm y.1)).val.hom a)
  change proj A = (flow.f ((c₀).symm y.1)).val.hom a at ha
  refine ⟨A, ha, Eventually.of_forall fun z => ?_⟩
  simp only [fibreMap, MarkedFlow.wordPlane, MarkedFlow.plane, movingUpper, Function.comp_apply,
    mobiusComplex, UpperHalfPlane.ofComplex_apply]
  rw [hy, ← ha]
  rfl

theorem MarkedFlow.word_path (a : W₄) {p : ℂ}
    (h : ∀ᶠ y in 𝓝 (c₀ x, p), RegularMap flow.plane y) (v : V) :
    ∀ᶠ t : ℝ in 𝓝 0, markedPath J₄ (flow.wordPlane a) (c₀ x) (c₀ v) p t =
      (flow.f (x + t • v)).val.hom a * markedPath J₄ flow.plane (c₀ x) (c₀ v) p t := by
  have hh := markedPath_change J₄ (a := fun z => (flow.f ((c₀).symm z)).val.hom a)
    h (flow.word_mobius a p) (c₀ v)
  simpa using hh

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
