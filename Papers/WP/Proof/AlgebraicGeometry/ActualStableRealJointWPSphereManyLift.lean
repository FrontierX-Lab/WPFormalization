import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyRebase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiNatural

/-! Conformal germs on the rebased disk share the original gauge at the anchor. -/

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

variable {flow} {w : ℂ} (B : flow.Rebase w)

def MarkedFlow.Rebase.lift (y : V) : ℍ ≃ₜ ℍ :=
  (B.j (flow.t y)).trans (flow.U y)

def MarkedFlow.Rebase.H (y : V) : ℂ → ℂ :=
  diskMove flow.b.toSL2R 1 flow.F (B.lift y)

theorem MarkedFlow.Rebase.lift_data (h : MarkedFlow.Control hₙ i flow) :
    ∀ᶠ y in 𝓝 x, LiftData flow.affineDisk (finitePatches B.ψ (flow.t y)) 1 (B.H y) := by
  have hd : flow.affineDisk 0 = flow.affineBase (flow.F.symm flow.b) :=
    centered_zero hₙ (Y₀ x) flow.anchor flow.F flow.b.toSL2R flow.b flow.b.toSL2R_smul_I
  have hf (l) : flow.φ l (flow.affineBase (flow.F.symm flow.b)) =
      B.ψ l (flow.affineBase (flow.F.symm flow.b)) := by
    rw [← hd]
    exact (flow.germ l).self_of_nhds.trans (B.origin l).self_of_nhds.symm
  filter_upwards [flow.target, B.move] with y hh he
  obtain ⟨hy, J, _, hb, hJ⟩ := hh
  obtain ⟨u, hu⟩ := diskMove_homeo flow.b.toSL2R 1 flow.F (B.lift y)
  refine ⟨diskMove_zero _ _ _ _ flow.b.toSL2R_smul_I ?_,
    ⟨u, fun w' => (hu w').symm⟩, _,
    sheet_regular hₙ (Pₙ) (Y₀ y) (flow.anchor.trans J) (flow.U y) (1 : SL₂)⁻¹ hb.1 hb.2, ?_⟩
  · rw [one_smul, MarkedFlow.Rebase.lift, Homeomorph.trans_apply, B.fixes _ _ hf, h.2.2]
  intro z _
  let u₀ := flow.F.symm (diskLift flow.b.toSL2R z)
  change read hₙ (Y₀ y) false (J (flow.anchor (π₀ ((flow.U y).symm
    (diskLift (1 : SL₂)⁻¹ (diskRead 1 (flow.U y (B.j (flow.t y) u₀)))))))) =
    flow.affineBase u₀ + 1 * finitePatches B.ψ (flow.t y) (flow.affineBase u₀)
  rw [diskLift_read, Homeomorph.symm_apply_apply, ← flow.base_loc, hJ, read_loc, he u₀,
    one_mul]

theorem MarkedFlow.Rebase.anchor :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ y, B.H y z =
      cayley (flow.U y (flow.F.symm (diskLift flow.b.toSL2R z))) := by
  have ht := (flow.affine_regular (mem_ball_self one_pos)).1.continuousAt
  have ha : ∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ l, flow.φ l (flow.affineDisk z) = B.ψ l (flow.affineDisk z) :=
    eventually_all.mpr fun l =>
      ht.eventually ((flow.germ l).trans (B.origin l).symm)
  filter_upwards [ha] with z he y
  unfold H diskMove lift
  rw [one_smul, Homeomorph.trans_apply]
  exact congrArg (fun u => cayley (flow.U y u)) (B.fixes (flow.t y) _ he)

theorem MarkedFlow.Rebase.H_zero :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (Function.uncurry B.H) (y, 0) := by
  let K (v : V × ℂ) := (c₀ v.1, v.2)
  have hk : ContDiff ℝ ∞ K := ((c₀).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have ht : Tendsto (fun y => (c₀ y, (0 : ℂ))) (𝓝 x) (𝓝 (c₀ x, 0)) :=
    (c₀).continuous.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually flow.disk] with y hy
  let A := fun v : V × ℂ => flow.U v.1 (flow.F.symm (diskLift flow.b.toSL2R v.2))
  have hv : ContDiffAt ℝ ∞ (fun v => (A v : ℂ)) (y, 0) := by
    have he : (fun v => (A v : ℂ)) = movingUpper (n := n) flow.F flow.b flow.U ∘ K := by
      funext v
      simp only [A, Function.comp_apply, movingUpper, K, ContinuousLinearEquiv.symm_apply_apply]
    rw [he]
    exact hy.1.comp (y, 0) hk.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun v => cayley (A v)) (y, 0) := by
    unfold cayley
    simp only [div_eq_mul_inv]
    exact (hv.sub contDiffAt_const).mul ((hv.add contDiffAt_const).inv
      (cayley_denominator_ne_zero (A (y, 0))))
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually B.anchor] with v hv
  exact hv v.1

theorem MarkedFlow.Rebase.H_regular (h : MarkedFlow.Control hₙ i flow) (hw : w ∈ 𝔻₀) :
    ∀ᶠ v : V × ℂ in 𝓝 (x, w),
      ContDiffAt ℝ ∞ (Function.uncurry B.H) v ∧ DifferentiableAt ℂ (B.H v.1) v.2 := by
  have hg := fun z (hz : z ∈ 𝔻₀) => flow.affine_regular hz
  obtain ⟨μ, d, hμ, h₀, hd, hs, hH⟩ := finite_family
    (τ := fun j y => flow.t y j) hg B.support B.smooth B.origin
    flow.parameter (fun j => congrFun flow.vanishes j) B.apart (B.lift_data h)
  have hh := finite_near hw hg B.smooth B.localZero (B.lift_data h)
  exact (natural_near hμ h₀ hd hs hH B.H_zero (mem_ball_zero_iff.mp hw) hh).and hh


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
