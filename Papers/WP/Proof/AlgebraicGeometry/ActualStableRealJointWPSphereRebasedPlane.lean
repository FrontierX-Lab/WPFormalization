import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedAnchor

/-! Holomorphic, locally univalent developing branches near arbitrary interior points. -/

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

variable {flow} {w : ℂ} (B : flow.Rebase w)

def MarkedFlow.Rebase.g := movingUpper flow.F flow.b B.lift

theorem MarkedFlow.Rebase.g_eq (p : Y × ℂ) :
    B.g p = inverseCayley (B.H ((c₀).symm p.1) p.2) := by
  let z := B.lift ((c₀).symm p.1) (flow.F.symm (diskLift flow.b.toSL2R p.2))
  have he : B.H ((c₀).symm p.1) p.2 = cayley z := by
    rw [H, diskMove, one_smul]
    rfl
  rw [he]
  exact congrArg UpperHalfPlane.coe (cayleyHomeomorph.symm_apply_apply z).symm

theorem MarkedFlow.Rebase.g_regular (h : MarkedFlow.Control i flow) (hw : w ∈ 𝔻₀) :
    ∀ᶠ p in 𝓝 (c₀ x, w), RegularMap B.g p := by
  let R := fun p : Y × ℂ => ((c₀).symm p.1, p.2)
  have he : R (c₀ x, w) = (x, w) := by simp [R]
  have hs₀ : ContDiff ℝ ∞ R := ((c₀).symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have ht : Tendsto R (𝓝 (c₀ x, w)) (𝓝 (x, w)) := he ▸ hs₀.continuous.continuousAt
  filter_upwards [ht.eventually (B.H_regular h hw).eventually_nhds,
    continuousAt_snd.eventually (isOpen_ball.eventually_mem hw)] with p hp hp'
  have hk : ContDiffAt ℝ ∞ (Function.uncurry B.H ∘ R) p :=
    hp.self_of_nhds.1.comp p hs₀.contDiffAt
  have hm : ContDiffAt ℂ ω inverseCayley (B.H (R p).1 p.2) := by
    unfold inverseCayley
    exact (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id)
      (one_sub_ne_zero_of_norm_lt_one _ (diskMove_mem _ _ _ _ _))
  have hf : AnalyticAt ℂ (B.H (R p).1) p.2 := by
    have hu : Tendsto (fun z => ((R p).1, z)) (𝓝 p.2) (𝓝 (R p)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact DifferentiableOn.analyticAt
      (s := {z | DifferentiableAt ℂ (B.H (R p).1) z})
      (fun _ hz => DifferentiableAt.differentiableWithinAt hz)
      (hu.eventually (hp.mono fun _ hv => hv.2))
  have ha : AnalyticAt ℂ (fibreMap B.g p) p.2 := by
    have hq : fibreMap B.g p = inverseCayley ∘ B.H (R p).1 := funext fun z => B.g_eq (p.1, z)
    rw [hq]
    exact hm.analyticAt.comp hf
  have hj : InjOn (fibreMap B.g p) 𝔻₀ := by
    intro s hs t ht hst
    have hk : diskLift flow.b.toSL2R s = diskLift flow.b.toSL2R t :=
      flow.F.symm.injective ((B.lift (R p).1).injective (UpperHalfPlane.coe_injective hst))
    rw [← diskRead_lift flow.b.toSL2R hs, ← diskRead_lift flow.b.toSL2R ht, hk]
  refine ⟨?_, UpperHalfPlane.im_pos _, ha.differentiableAt,
    Uniformization.deriv_ne_zero_of_injOn ha (isOpen_ball.mem_nhds hp') hj⟩
  have hn : ContDiffAt ℝ ∞ (inverseCayley ∘ Function.uncurry B.H ∘ R) p :=
    ((hm.restrict_scalars ℝ).of_le (by simp)).comp p hk
  apply hn.congr_of_eventuallyEq
  filter_upwards with y
  exact B.g_eq y

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
