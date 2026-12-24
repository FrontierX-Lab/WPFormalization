import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereLifted

/-! Simultaneous uniformization of the actual moving four-pointed curve on a chart. -/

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

theorem marked_family (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ (r : V → Raw) (F : ℍ ≃ₜ ℍ) (L : V → ℍ ≃ₜ ℍ) (b : ℍ) (r₀ : Raw)
      (G φ : ℂ → ℂ) (t : V → ℂ), Equivariant h₄ F r₀ ∧
      (∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0) ∧
      HasCompactSupport φ ∧ ContDiff ℝ 1 φ ∧ AnalyticAt ℝ t x ∧ t x = 0 ∧
      φ =ᶠ[𝓝 (G 0)] 0 ∧
      (∀ (a : Deck (R₄).val) (A : SL₂), Physical.Holonomy.proj A = r₀.val.hom a →
        ∀ j, G (diskOrbit b.toSL2R A b j) = G 0) ∧
      ∀ᶠ y in 𝓝 x, (∃ _ : Smooth (Y₀ y).prestable.projection,
        UniformizedBy h₄ (Y₀ y) (r y)) ∧ Equivariant h₄ (L y) (r y) ∧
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
      (∃ _ : Smooth (Y₀ y).prestable.projection, UniformizedBy h₄ (Y₀ y) r) ∧
        Equivariant h₄ L r ∧ LiftData G φ (t y) (diskMove b.toSL2R (diskCenter F L b) F L) := by
    by_cases hy : W y
    · obtain ⟨hS, J, hJ, hj⟩ := hy
      have hJ' (z) : J (loc h₄ (Y₀ x) false z) =
          loc h₄ (Y₀ y) false (z + t y * φ z) := by
        rw [hJ, Complex.real_smul, mul_comm (t y)]
      obtain ⟨r, L, hu, hL⟩ := endpoint h₄ (Y₀ x) E F (Y₀ y) he hE b J φ (t y) hJ' hj
      exact ⟨r, L, fun _ => ⟨⟨hS, hu⟩, hL⟩⟩
    exact ⟨r₀, F, fun h' => (hy h').elim⟩
  choose r L hL using h
  refine ⟨r, F, L, b, r₀, G, φ, t, heq,
    sheet_regular h₄ P₄ (Y₀ x) E F b.toSL2R he hf, hs, hc, ht, ht₀, ?_, ?_, ?_⟩
  · unfold G
    rwa [hb']
  · intro c A hA j
    unfold G
    rw [hb', sheet, diskLift, diskOrbit_reference b.toSL2R F b heq hA j]
  filter_upwards [hm] with y hy using hL y hy

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
