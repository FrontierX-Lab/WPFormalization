import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMotionFamily

/-! Four unramified disk samples for every nonidentity word in the actual uniformizing family. -/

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

open Physical.Holonomy
open MeasureTheory

theorem samples (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ (r : V → Raw) (H : V → ℂ → ℂ) (μ : V → Coeff) (d : ℝ),
      (∀ᶠ y in 𝓝 x, ∃ _ : Smooth (Y₀ y).prestable.projection, UniformizedBy h₄ (Y₀ y) (r y)) ∧
      AnalyticAt ℝ μ x ∧ μ x = 0 ∧ 0 < d ∧
      (∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) d → μ y z = 0) ∧
      (∀ᶠ y in 𝓝 x, (∀ᵐ z, z ∈ 𝔻₀ → dbar (H y) z = μ y z * dz (H y) z) ∧
        H y 0 = 0 ∧ (∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 (H y) z) ∧
        (∀ z ∈ ball (0 : ℂ) d, DifferentiableAt ℂ (H y) z) ∧ deriv (H y) 0 ≠ 0 ∧
        ∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ z : ↥𝔻₀, H y z = (u z).val) ∧
      ∀ (a : Deck (R₄).val) (A : V → SL₂), a ≠ 1 →
        (∀ᶠ y in 𝓝 x, proj (A y) = (r y).val.hom a) →
        ∃ z : Fin 4 → ℂ, (∀ j, ‖z j‖ < 1) ∧ (z 1 ≠ z 0 ∧ z 3 ≠ z 2) ∧
          (∀ j, ∀ᶠ v : V × ℂ in 𝓝 (x, z j), DifferentiableAt ℂ (H v.1) v.2) ∧
          ∀ᶠ y in 𝓝 x, ∃ (T : SL₂) (w : ℍ),
            ∀ j, H y (z j) = cayley (T • (A y ^ j.val • w)) := by
  obtain ⟨r, F, L, b, r₀, G, φ, t, he, hg, hs, hc, ht, ht₀, hz, ho, hu⟩ :=
    marked_family i x hx
  let H := fun y => diskMove b.toSL2R (diskCenter F (L y) b) F (L y)
  have hl : ∀ᶠ y in 𝓝 x, LiftData G φ (t y) (H y) := hu.mono fun _ h => h.2.2
  obtain ⟨μ, d, hm⟩ := lift_family hg hs hc hz ht ht₀ hl
  refine ⟨r, H, μ, d, hu.mono fun _ h => h.1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
    hm.2.2.2.2, ?_⟩
  intro a A ha hA
  obtain ⟨A₀, hA₀⟩ := QuotientGroup.mk_surjective (r₀.val.hom a)
  change proj A₀ = r₀.val.hom a at hA₀
  refine ⟨diskOrbit b.toSL2R A₀ b, diskOrbit_mem _ _ _, diskOrbit_ne _ F b he ha hA₀, ?_, ?_⟩
  · intro j
    refine holomorphic_near ?_ hg hc ?_ hl
    · rw [mem_ball, dist_zero_right]
      exact diskOrbit_mem _ _ _ _
    rw [ho a A₀ hA₀ j]
    exact hz
  filter_upwards [hu, hA] with y hy hy'
  exact ⟨diskCenter F (L y) b, L y (F.symm b),
    diskMove_orbit _ _ F (L y) b he hy.2.1 hA₀ hy'⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
