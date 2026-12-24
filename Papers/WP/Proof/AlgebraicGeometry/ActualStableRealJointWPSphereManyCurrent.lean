import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyCompare

/-! The affine current descends under branch changes with the genuine velocity cocycle. -/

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

variable {r s : Model (WP.dimension 0 n) × ℂ → ℍ} {z : ℂ}

def MarkedFlow.localZ (r : Y × ℂ → ℍ) (v : V) (z : ℂ) : Mat :=
  markedCurrent Jₙ (flow.branch r) (c₀ x) (c₀ v) (flow.affineDisk z)

theorem MarkedFlow.localZ_deck (v : V) (a : Wₙ)
    (hr : flow.At r z) (hs : flow.At s (flow.deck a z)) :
    flow.localZ s v (flow.deck a z) =
      velocity flow.regular v a + act ((flow.f x).val.hom a) (flow.localZ r v z) := by
  let α := fun y => (flow.f ((c₀).symm y)).val.hom a
  have hg := hr.2.2.mono fun _ hy => hy.1
  have hh := markedPath_change Jₙ (a := α) hg (flow.compare_mobius a hr hs) (c₀ v)
  obtain ⟨_, hw⟩ := marked_current Jₙ hg
  obtain ⟨_, hu⟩ := marked_current Jₙ (hs.2.2.mono fun _ hy => hy.1)
  let γ := fun t : ℝ => x + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have ht : γ 0 = x := by simp [γ]
  have hj := (velocity_along flow.regular γ ht hd a).mul (hw (c₀ v)).1
  rw [Function.comp_apply, ht] at hj
  apply (hu (c₀ v)).1.unique
  apply hj.congr
  filter_upwards [hh] with t h'
  simpa [Function.comp_def, γ, α, flow.deck_proj] using h'.symm

theorem MarkedFlow.localZ_eq (v : V) (hz : z ∈ 𝔻₀)
    (hr : flow.At r z) (hs : flow.At s z) :
    flow.localZ s v z = flow.localZ r v z := by
  have hs' : flow.At s (flow.deck 1 z) := by rw [flow.deck_one hz]; exact hs
  have he := flow.localZ_deck v 1 hr hs'
  have ht := velocity_cocycle flow.regular v 1 1
  rw [one_mul, map_one, act_one] at ht
  have h₁ : velocity flow.regular v 1 = 0 := add_right_cancel (ht.symm.trans (zero_add _).symm)
  rw [flow.deck_one hz, h₁, map_one, act_one, zero_add] at he
  exact he

variable {r : Model (WP.dimension 0 n) × ℂ → ℍ} {z : ℂ}

def MarkedFlow.Z (h : MarkedFlow.Control hₙ i flow) (v : V) (z : ℂ) : Mat := by
  classical
  exact if hz : z ∈ 𝔻₀ then
    flow.localZ (flow.branches h hz).choose v z else 0

theorem MarkedFlow.Z_at (h : MarkedFlow.Control hₙ i flow) (v : V)
    (hz : z ∈ 𝔻₀) (hr : flow.At r z) : flow.Z h v z = flow.localZ r v z := by
  rw [Z, dite_eq_left hz]
  exact flow.localZ_eq v hz hr (flow.branches h hz).choose_spec.self_of_nhds

theorem MarkedFlow.Z_near (h : MarkedFlow.Control hₙ i flow) (v : V)
    (hz : z ∈ 𝔻₀) (hr : ∀ᶠ w in 𝓝 z, flow.At r w) :
    flow.Z h v =ᶠ[𝓝 z] markedCurrent Jₙ (flow.branch r) (c₀ x) (c₀ v) ∘ flow.affineDisk := by
  filter_upwards [hr, isOpen_ball.eventually_mem hz] with w hw hw'
  exact flow.Z_at h v hw' hw

theorem MarkedFlow.Z_deck (h : MarkedFlow.Control hₙ i flow) (v : V) (a : Wₙ)
    {z : ℂ} (hz : z ∈ 𝔻₀) :
    flow.Z h v (flow.deck a z) =
      velocity flow.regular v a + act ((flow.f x).val.hom a) (flow.Z h v z) := by
  obtain ⟨r, hr⟩ := flow.branches h hz
  obtain ⟨s, hs⟩ := flow.branches h (flow.deck_mem a z)
  rw [flow.Z_at h v hz hr.self_of_nhds, flow.Z_at h v (flow.deck_mem a z) hs.self_of_nhds]
  exact flow.localZ_deck v a hr.self_of_nhds hs.self_of_nhds

theorem MarkedFlow.Z_smooth (h : MarkedFlow.Control hₙ i flow) (v : V) :
    ContDiffOn ℝ ∞ (flow.Z h v) 𝔻₀ := by
  intro z hz
  obtain ⟨r, hr⟩ := flow.branches h hz
  obtain ⟨_, hc⟩ := marked_current Jₙ (hr.self_of_nhds.2.2.mono fun _ hy => hy.1)
  have hb : ContDiffAt ℝ ∞ flow.affineDisk z :=
    (flow.affine_regular hz).1.contDiffAt.restrict_scalars ℝ
  exact (((hc (c₀ v)).2.1.comp z hb).congr_of_eventuallyEq (flow.Z_near h v hz hr))
    |>.contDiffWithinAt


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
