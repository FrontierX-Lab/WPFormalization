import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereBasedFamily

/-! Common normalization for marked holonomy and the analytic moving disk. -/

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
variable (i : Index (families h₄))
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

def movingUpper (F : ℍ ≃ₜ ℍ) (b : ℍ) (U : V → ℍ ≃ₜ ℍ) (v : Y × ℂ) : ℂ :=
  U ((c₀).symm v.1) (F.symm (diskLift b.toSL2R v.2))

structure MarkedFlow (x : V) [Smooth (Y₀ x).prestable.projection] where
  anchor : Cₛ ≃ₜ Surface h₄ (Y₀ x)
  F : ℍ ≃ₜ ℍ
  b : ℍ
  U : V → ℍ ≃ₜ ℍ
  f : V → Raw
  r : Raw
  φ : ℂ → ℂ
  t : V → ℂ
  source : BasedPlane (Y₀ x) anchor F
  base : Equivariant h₄ F r
  parameter : AnalyticAt ℝ t x
  vanishes : t x = 0
  germ : φ =ᶠ[𝓝 (sheet h₄ (Y₀ x) anchor F b.toSL2R 0)] 0
  regular : Holonomy.Regular f x
  disk : ∀ᶠ p in 𝓝 (c₀ x, (0 : ℂ)), RegularMap (movingUpper F b U) p
  equiv : ∀ᶠ y in 𝓝 x, Equivariant h₄ (U y) (f y)
  target : ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Y₀ y).prestable.projection)
    (J : Surface h₄ (Y₀ x) ≃ₜ Surface h₄ (Y₀ y)),
    UniformizedBy h₄ (Y₀ y) (f y) ∧ BasedPlane (Y₀ y) (anchor.trans J) (U y) ∧
    ∀ z, J (loc h₄ (Y₀ x) false z) = loc h₄ (Y₀ y) false (z + t y * φ z)

theorem marked_flow (x : V) (hx : x ∈ smoothOpen h₄ i) :
    let _ := hx.2
    Nonempty (MarkedFlow i x) := by
  let _ := hx.2
  obtain ⟨E, r, F, L, b, r₀, φ, t, he, hF, hg, hs, hc, ht, ht₀, hz, ho, hu⟩ :=
    based_family i x hx
  let G := sheet h₄ (Y₀ x) E F b.toSL2R
  let H := centredDisk b F L
  have hl : ∀ᶠ y in 𝓝 x, LiftData G φ (t y) (H y) := hu.mono fun _ h => h.2.2
  obtain ⟨μ, d, hμ, h₀, hd, hsm, hH⟩ := lift_family hg hs hc hz ht ht₀ hl
  refine ⟨⟨E, F, b, calibratedLift b F L, calibrated b F L r, r₀, φ, t,
    hF, he, ht, ht₀, hz, ?_, calibrated_map_regular b F L hμ h₀ hd hsm hH, ?_, ?_⟩⟩
  · refine calibrated_regular (r₀ := r₀) b F L he (hu.mono fun _ h => h.2.1)
      hμ h₀ hd hsm hH ?_
    intro a A _ hA
    refine holomorphic_near ?_ hg hc ?_ hl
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
    hb.rotate _ (calibration b F L y), hJ⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
