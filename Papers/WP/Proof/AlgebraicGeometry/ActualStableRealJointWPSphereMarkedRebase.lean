import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiNatural

/-! Changing the disk lift without changing the target marked representation. -/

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

structure MarkedFlow.Rebase (w : ℂ) where
  ψ : ℂ → ℂ
  j : ℂ → ℍ ≃ₜ ℍ
  support : HasCompactSupport ψ
  smooth : ContDiff ℝ 1 ψ
  origin : ψ =ᶠ[𝓝 (flow.affineDisk 0)] 0
  localZero : ψ =ᶠ[𝓝 (flow.affineDisk w)] 0
  continuous : ∀ u, ContinuousAt (fun v : ℂ × ℍ => j v.1 v.2) (0, u)
  identity : ∀ u, j 0 u = u
  fixes : ∀ t u, flow.φ (flow.affineBase u) = ψ (flow.affineBase u) → j t u = u
  move : ∀ᶠ y in 𝓝 x, ∀ u, flow.affineBase (j (flow.t y) u) +
    flow.t y * flow.φ (flow.affineBase (j (flow.t y) u)) =
    flow.affineBase u + flow.t y * ψ (flow.affineBase u)

theorem MarkedFlow.rebase (h : MarkedFlow.Control i flow) (w : ℂ) :
    Nonempty (flow.Rebase w) := by
  obtain ⟨ψ, j, hs, hc, ha, hw, hj, he, hf, ht⟩ := flow.switch h w
  exact ⟨ψ, j, hs, hc, ha, hw, hj, he, hf, ht⟩

variable {flow} {w : ℂ} (B : flow.Rebase w)

def MarkedFlow.Rebase.lift (y : V) : ℍ ≃ₜ ℍ :=
  (B.j (flow.t y)).trans (flow.U y)

def MarkedFlow.Rebase.H (y : V) : ℂ → ℂ :=
  diskMove flow.b.toSL2R 1 flow.F (B.lift y)

theorem MarkedFlow.Rebase.lift_data (h : MarkedFlow.Control i flow) :
    ∀ᶠ y in 𝓝 x, LiftData flow.affineDisk B.ψ (flow.t y) (B.H y) := by
  have hd : flow.affineDisk 0 = flow.affineBase (flow.F.symm flow.b) :=
    centered_zero h₄ (Y₀ x) flow.anchor flow.F flow.b.toSL2R flow.b flow.b.toSL2R_smul_I
  have hf : flow.φ (flow.affineBase (flow.F.symm flow.b)) =
      B.ψ (flow.affineBase (flow.F.symm flow.b)) := by
    rw [← hd]
    exact flow.germ.self_of_nhds.trans B.origin.self_of_nhds.symm
  filter_upwards [flow.target, B.move] with y hh he
  obtain ⟨hy, J, _, hb, hJ⟩ := hh
  obtain ⟨u, hu⟩ := diskMove_homeo flow.b.toSL2R 1 flow.F (B.lift y)
  refine ⟨diskMove_zero _ _ _ _ flow.b.toSL2R_smul_I ?_,
    ⟨u, fun w' => (hu w').symm⟩, _,
    sheet_regular h₄ (P₄) (Y₀ y) (flow.anchor.trans J) (flow.U y) (1 : SL₂)⁻¹ hb.1 hb.2, ?_⟩
  · rw [one_smul, MarkedFlow.Rebase.lift, Homeomorph.trans_apply, B.fixes _ _ hf, h.2.2]
  intro z _
  let u₀ := flow.F.symm (diskLift flow.b.toSL2R z)
  change read h₄ (Y₀ y) false (J (flow.anchor (π₀ ((flow.U y).symm
    (diskLift (1 : SL₂)⁻¹ (diskRead 1 (flow.U y (B.j (flow.t y) u₀)))))))) =
    flow.affineBase u₀ + flow.t y * B.ψ (flow.affineBase u₀)
  rw [diskLift_read, Homeomorph.symm_apply_apply, ← flow.base_loc, hJ, read_loc, he u₀]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
