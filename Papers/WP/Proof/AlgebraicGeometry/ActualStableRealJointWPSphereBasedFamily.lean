import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereBasedPlane

/-! An anchored uniformization on the four-point chart with its true projection. -/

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

theorem based_family (x : V) (hx : x ∈ smoothOpen h₄ i) :
    let _ := hx.2
    ∃ (E : Cₛ ≃ₜ Surface h₄ (Y₀ x)) (r : V → Raw) (F : ℍ ≃ₜ ℍ) (L : V → ℍ ≃ₜ ℍ) (b : ℍ) (r₀ : Raw)
      (φ : ℂ → ℂ) (t : V → ℂ),
      let G := sheet h₄ (Y₀ x) E F b.toSL2R
      Equivariant h₄ F r₀ ∧ BasedPlane (Y₀ x) E F ∧
      (∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0) ∧
      HasCompactSupport φ ∧ ContDiff ℝ 1 φ ∧ AnalyticAt ℝ t x ∧ t x = 0 ∧
      φ =ᶠ[𝓝 (G 0)] 0 ∧
      (∀ (a : Deck (R₄).val) (A : SL₂), Physical.Holonomy.proj A = r₀.val.hom a →
        ∀ j, G (diskOrbit b.toSL2R A b j) = G 0) ∧
      ∀ᶠ y in 𝓝 x, (∃ (_ : Smooth (Y₀ y).prestable.projection)
        (J : Surface h₄ (Y₀ x) ≃ₜ Surface h₄ (Y₀ y)),
        UniformizedBy h₄ (Y₀ y) (r y) ∧ BasedPlane (Y₀ y) (E.trans J) (L y) ∧
        ∀ z, J (loc h₄ (Y₀ x) false z) = loc h₄ (Y₀ y) false (z + t y * φ z)) ∧
        Equivariant h₄ (L y) (r y) ∧
        LiftData G φ (t y) (diskMove b.toSL2R (diskCenter F (L y) b) F (L y)) := by
  classical
  let _ := hx.2
  obtain ⟨a, χ, t, ht, ht₀, _, h₀, _, hm⟩ := moving_fourth i x hx
  let φ := fun z => (χ z : ℂ)
  have hz : φ =ᶠ[𝓝 0] 0 := by
    filter_upwards [h₀] with z h using by simp [φ, h]
  have hc : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hs : HasCompactSupport φ :=
    χ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨E, r₀, F, he, hE, heq, hf⟩ := start h₄ (Y₀ x)
  obtain ⟨b, hb⟩ := centered h₄ P₄ (Y₀ x) E F he hz
  let G := sheet h₄ (Y₀ x) E F b.toSL2R
  have hb' := centered_zero h₄ (Y₀ x) E F b.toSL2R b b.toSL2R_smul_I
  let W := fun y : V => (∃ (_ : Smooth (Y₀ y).prestable.projection)
      (J : Surface h₄ (Y₀ x) ≃ₜ Surface h₄ (Y₀ y)),
      (∀ z, J (loc h₄ (Y₀ x) false z) = loc h₄ (Y₀ y) false (z + χ z • t y)) ∧
      ∀ j, J (marked h₄ j) = marked h₄ j ∧
        ∀ᶠ u in 𝓝 (marked h₄ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J u)
  have h (y : V) : ∃ (r : Raw) (L : ℍ ≃ₜ ℍ), W y →
      (∃ (_ : Smooth (Y₀ y).prestable.projection)
        (J : Surface h₄ (Y₀ x) ≃ₜ Surface h₄ (Y₀ y)),
        UniformizedBy h₄ (Y₀ y) r ∧ BasedPlane (Y₀ y) (E.trans J) L ∧
        ∀ z, J (loc h₄ (Y₀ x) false z) = loc h₄ (Y₀ y) false (z + t y * φ z)) ∧
        Equivariant h₄ L r ∧ LiftData G φ (t y) (diskMove b.toSL2R (diskCenter F L b) F L) := by
    by_cases hy : W y
    · obtain ⟨hS, J, hJ, hj⟩ := hy
      have hJ' (z) : J (loc h₄ (Y₀ x) false z) =
          loc h₄ (Y₀ y) false (z + t y * φ z) := by
        rw [hJ, Complex.real_smul, mul_comm (t y)]
      obtain ⟨r, L, hu, hL, hB⟩ := based_endpoint (Y₀ x) (Y₀ y) E he hE J hj
      exact ⟨r, L, fun _ => ⟨⟨hS, J, hu, hB, hJ'⟩, hL,
        lifts_motion h₄ (P₄) (Y₀ x) E F b.toSL2R (Y₀ y) J L he φ (t y) hJ'
          (fun j => (hj j).1) hB.2 b b.toSL2R_smul_I⟩⟩
    exact ⟨r₀, F, fun h' => (hy h').elim⟩
  choose r L hL using h
  refine ⟨E, r, F, L, b, r₀, φ, t, heq, ⟨he, hf⟩,
    sheet_regular h₄ P₄ (Y₀ x) E F b.toSL2R he hf, hs, hc, ht, ht₀, ?_, ?_, ?_⟩
  · rwa [hb']
  · intro c A hA j
    rw [hb', sheet, diskLift, diskOrbit_reference b.toSL2R F b heq hA j]
  filter_upwards [hm] with y hy using hL y hy

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
