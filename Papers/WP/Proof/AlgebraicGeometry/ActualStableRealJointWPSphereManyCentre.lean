import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyEndpoint

/-! A common conformal neighborhood for all disjoint motions. -/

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

variable {n : ℕ} (h : 2 < 2 * 0 + n)
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n h
local notation "Pₙ" => actualWPPeripheral 0 n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory


variable (hr : 2 < 2 * 0 + n) {R : CofiniteSurfaceGroup}
  (P : PeripheralSystem R.val n)
  (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]
  (E : CompleteSurface R.val ≃ₜ Surface hr C) (F : ℍ ≃ₜ ℍ) (S : SL(2, ℝ))

open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedWP

theorem centred (hE : ∀ j, E (referenceCentre P j) = marked hr j)
    {φ : Fin (n - 3) → ℂ → ℂ} (hφ : ∀ i, φ i =ᶠ[𝓝 0] 0) :
    ∃ b : ℍ, ∀ i, φ i =ᶠ[𝓝 (read hr C false (E (referenceProjection R (F.symm b))))] 0 := by
  let j := three hr 0
  let f := read hr C false ∘ E
  have hv : E (referenceCentre P j) = loc hr C false 0 := (hE j).trans (loc_zero hr C).symm
  have hy : ContinuousAt f (referenceCentre P j) := by
    apply ContinuousAt.comp _ E.continuous.continuousAt
    rw [hv]
    exact (read_analytic hr C false 0).continuousAt
  have hh : f (referenceCentre P j) = 0 := by
    simp only [f, Function.comp_apply, hv, read_loc]
  have hn : ∀ᶠ v in 𝓝 (referenceCentre P j), ∀ i, φ i =ᶠ[𝓝 (f v)] 0 :=
    eventually_all.mpr fun i => hy.eventually (by rw [hh]; exact (hφ i).eventually_nhds)
  let U := {v | ∀ i, φ i =ᶠ[𝓝 (f v)] 0}
  obtain ⟨_, hu, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint (linearGroup R.val) (referenceCentre P j)) (_root_.interior U)
      (interior_mem_nhds.mpr hn)
  obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective (linearGroup R.val) q
  refine ⟨F w, ?_⟩
  rw [F.symm_apply_apply]
  exact (show oldPoint (linearGroup R.val)
      (OrbitSurface.projection (linearGroup R.val) w) ∈ U from interior_subset hu)


theorem finite_near {X : Type} [TopologicalSpace X] {x : X}
    {G : ℂ → ℂ} {H : X → ℂ → ℂ}
    {w : ℂ} {ι : Type} [Fintype ι] {Φ : ι → ℂ → ℂ} {t : X → ι → ℂ}
    (hw : w ∈ 𝔻₀) (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hc : ∀ i, ContDiff ℝ 1 (Φ i)) (hz : ∀ i, Φ i =ᶠ[𝓝 (G w)] 0)
    (hH : ∀ᶠ y in 𝓝 x, LiftData G (finitePatches Φ (t y)) 1 (H y)) :
    ∀ᶠ v : X × ℂ in 𝓝 (x, w), DifferentiableAt ℂ (H v.1) v.2 := by
  have hu : ∀ᶠ z in 𝓝 w, ∀ i, Φ i =ᶠ[𝓝 (G z)] 0 :=
    eventually_all.mpr fun i => (hg w hw).1.continuousAt.eventually (hz i).eventually_nhds
  filter_upwards [continuousAt_fst.eventually hH,
    continuousAt_snd.eventually ((isOpen_ball.eventually_mem hw).and hu)] with v hy hv
  exact (lifted hy (hg _ hv.1).1 (finite_smooth hc _) hv.1).2.1 (finite_off hv.2 _)

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
