import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedCurrent

/-! Local inverse branches with a common affine coordinate. -/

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

def MarkedFlow.branch (r : Y × ℂ → ℍ) (p : Y × ℂ) : ℂ :=
  flow.U ((c₀).symm p.1) (r p)

def MarkedFlow.At (r : Y × ℂ → ℍ) (z : ℂ) : Prop :=
  ContinuousAt r (c₀ x, flow.affineDisk z) ∧
  r (c₀ x, flow.affineDisk z) = flow.F.symm (diskLift flow.b.toSL2R z) ∧
  ∀ᶠ p in 𝓝 (c₀ x, flow.affineDisk z), RegularMap (flow.branch r) p ∧
    flow.affineBase (r p) + flow.t ((c₀).symm p.1) * flow.φ (flow.affineBase (r p)) = p.2

variable {flow} {w : ℂ} (B : flow.Rebase w)

def MarkedFlow.Rebase.sourceLift (p : Y × ℂ) : ℍ :=
  B.j (flow.t ((c₀).symm p.1)) (flow.F.symm (diskLift flow.b.toSL2R p.2))

theorem MarkedFlow.Rebase.source_center (z : ℂ) :
    B.sourceLift (c₀ x, z) = flow.F.symm (diskLift flow.b.toSL2R z) := by
  rw [sourceLift, ContinuousLinearEquiv.symm_apply_apply, flow.vanishes, B.identity]

theorem MarkedFlow.Rebase.source_continuous {z : ℂ} (hz : z ∈ 𝔻₀) :
    ContinuousAt B.sourceLift (c₀ x, z) := by
  let f (p : Y × ℂ) := (flow.t ((c₀).symm p.1),
    flow.F.symm (diskLift flow.b.toSL2R p.2))
  have h : ContinuousAt f (c₀ x, z) := by
    have ht : ContinuousAt flow.t ((c₀).symm (c₀ x)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact flow.parameter.continuousAt
    exact (ht.comp (f := fun p : Y × ℂ => (c₀).symm p.1)
      ((c₀).symm.continuous.comp continuous_fst).continuousAt).prodMk
      (flow.F.symm.continuous.continuousAt.comp
        ((diskLift_smooth flow.b.toSL2R hz).continuousAt.comp
          (f := Prod.snd) (x := (c₀ x, z)) continuousAt_snd))
  have h' : ContinuousAt (fun v : ℂ × ℍ => B.j v.1 v.2) (f (c₀ x, z)) := by
    simpa [f, flow.vanishes] using B.continuous (flow.F.symm (diskLift flow.b.toSL2R z))
  exact h'.comp h

theorem MarkedFlow.Rebase.source_regular (h : MarkedFlow.Control i flow) (hw : w ∈ 𝔻₀) :
    ∀ᶠ p in 𝓝 (c₀ x, w), RegularMap B.g p ∧
      flow.affineBase (B.sourceLift p) + flow.t ((c₀).symm p.1) *
        flow.φ (flow.affineBase (B.sourceLift p)) = flow.affineDisk p.2 := by
  have ht : Tendsto (fun p : Y × ℂ => (c₀).symm p.1) (𝓝 (c₀ x, w)) (𝓝 x) := by
    simpa [Function.comp_def] using ((c₀).symm.continuous.comp continuous_fst).tendsto (c₀ x, w)
  have hz : ∀ᶠ z in 𝓝 w, B.ψ (flow.affineDisk z) = 0 :=
    (flow.affine_regular hw).1.continuousAt.eventually B.localZero
  filter_upwards [B.g_regular h hw, ht.eventually B.move,
    continuousAt_snd.eventually hz] with p hp he hv
  refine ⟨hp, (he _).trans ?_⟩
  change flow.affineDisk p.2 + flow.t ((c₀).symm p.1) * B.ψ (flow.affineDisk p.2) = _
  rw [hv, mul_zero, add_zero]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
