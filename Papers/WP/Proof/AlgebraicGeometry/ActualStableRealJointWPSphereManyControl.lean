import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyFamily

/-! Calibrated marked holonomy for a disjoint system of moving punctures. -/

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

def movingUpper (F : ℍ ≃ₜ ℍ) (b : ℍ) (U : V → ℍ ≃ₜ ℍ) (v : Y × ℂ) : ℂ :=
  U ((c₀).symm v.1) (F.symm (diskLift b.toSL2R v.2))

structure MarkedFlow (x : V) [Smooth (Y₀ x).prestable.projection] where
  anchor : Cₛ ≃ₜ Surface h (Y₀ x)
  F : ℍ ≃ₜ ℍ
  b : ℍ
  U : V → ℍ ≃ₜ ℍ
  f : V → Raw
  r : Raw
  φ : Iₙ → ℂ → ℂ
  t : V → Iₙ → ℂ
  source : BasedPlane h (Y₀ x) anchor F
  base : Equivariant h F r
  parameter : ∀ j, AnalyticAt ℝ (fun y => t y j) x
  vanishes : t x = 0
  germ : ∀ j, φ j =ᶠ[𝓝 (sheet h (Y₀ x) anchor F b.toSL2R 0)] 0
  disjoint : ∀ w, ∃ j, ∀ k, k ≠ j → φ k =ᶠ[𝓝 w] 0
  regular : Holonomy.Regular f x
  disk : ∀ᶠ p in 𝓝 (c₀ x, (0 : ℂ)), RegularMap (movingUpper (n := n) F b U) p
  equiv : ∀ᶠ y in 𝓝 x, Equivariant h (U y) (f y)
  target : ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Y₀ y).prestable.projection)
    (J : Surface h (Y₀ x) ≃ₜ Surface h (Y₀ y)),
    UniformizedBy h (Y₀ y) (f y) ∧ BasedPlane h (Y₀ y) (anchor.trans J) (U y) ∧
    ∀ z, J (loc h (Y₀ x) false z) = loc h (Y₀ y) false (z + finitePatches φ (t y) z)

def MarkedFlow.Control {x : V} [Smooth (Y₀ x).prestable.projection] (flow : MarkedFlow h i x) :=
  (∀ j, HasCompactSupport (flow.φ j)) ∧ (∀ j, ContDiff ℝ 1 (flow.φ j)) ∧
    ∀ y, flow.U y (flow.F.symm flow.b) = UpperHalfPlane.I

theorem controlled_flow (hn : 4 ≤ n) (x : V) (hx : x ∈ smoothOpen h i) :
    let _ := hx.2
    ∃ flow : MarkedFlow h i x, MarkedFlow.Control h i flow := by
  let _ := hx.2
  obtain ⟨E, r, F, L, b, r₀, φ, t, he, hF, hg, hs, hc, ht, ht₀, hz, hsep, ho, hu⟩ :=
    based_family h i hn x hx
  let G := sheet h (Y₀ x) E F b.toSL2R
  let H := centredDisk b F L
  have hl : ∀ᶠ y in 𝓝 x, LiftData G (finitePatches φ (t y)) 1 (H y) :=
    hu.mono fun _ h => h.2.2
  obtain ⟨μ, d, hμ, h₀, hd, hsm, hH⟩ := finite_family
    (τ := fun j y => t y j) hg hs hc hz ht (fun j => congrFun ht₀ j) hsep hl
  refine ⟨⟨E, F, b, calibratedLift b F L, calibrated b F L r, r₀, φ, t,
    hF, he, ht, ht₀, hz, hsep, ?_, calibrated_map_regular b F L hμ h₀ hd hsm hH, ?_, ?_⟩,
    hs, hc, fun y => calibration_origin b F L y⟩
  · refine calibrated_regular (r₀ := r₀) b F L he (hu.mono fun _ h => h.2.1)
      hμ h₀ hd hsm hH ?_
    intro a A _ hA
    refine finite_near ?_ hg hc ?_ hl
    · rw [mem_ball, dist_zero_right]
      exact diskOrbit_mem _ _ _ _
    rw [ho a A hA 1]
    exact hz
  · filter_upwards [hu] with y hy
    intro a z
    rw [calibrated_action]
    change calibration b F L y • L y ((a : PSL2) • z) =
      calibration b F L y • ((r y).val.hom a •
        ((calibration b F L y)⁻¹ • calibration b F L y • L y z))
    rw [inv_smul_smul, hy.2.1]
  filter_upwards [hu] with y hy
  obtain ⟨hs', J, hj, hb, hJ⟩ := hy.1
  exact ⟨hs', J, uniformization_congr hj (calibrated_class b F L r y),
    hb.rotate h _ (calibration b F L y), hJ⟩


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
