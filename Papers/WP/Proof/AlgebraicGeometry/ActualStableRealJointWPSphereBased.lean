import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCentered
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLiftFamily

/-! Produce the original uniformization and equivariance from the same marked developing map. -/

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
variable {n : ℕ} (hr : 2 < 2 * 0 + n)
local notation "R₁" => actualWPReference 0 n hr
local notation "P₁" => actualWPPeripheral 0 n hr
local notation "Raw" => MarkedRepresentation P₁ 0
variable (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]

def Equivariant (F : ℍ ≃ₜ ℍ) (ρ : Raw) : Prop :=
  ∀ (a : Deck (R₁).val) z, F ((a : PSL2) • z) = ρ.val.hom a • F z

theorem based (E : CompleteSurface (R₁).val ≃ₜ Surface hr C)
    (he : ∀ j, E (referenceCentre P₁ j) = marked hr j)
    (hE : ∀ j, ∀ᶠ w in 𝓝 (referenceCentre P₁ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w) :
    ∃ (r : Raw) (F : ℍ ≃ₜ ℍ), Equivariant hr F r ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R₁) ∘ F.symm) ∧
      UniformizedBy hr C r := by
  obtain ⟨ρ, F, ha, ho, hf, hu⟩ := marking P₁ (by omega) E hE
  have h := marked_ends P₁ F hu
  let r : Raw := ⟨ρ, (actual_zero_mixedAdmissible_iff P₁ ρ).mpr
    (admissible P₁ ρ F ha ho h)⟩
  obtain ⟨K, hK⟩ := analytic_filling r E F ha h hf
  refine ⟨r, F, ha, hf, K, fun i => ?_⟩
  rw [← he i, hK]

theorem start :
    ∃ (E : CompleteSurface (R₁).val ≃ₜ Surface hr C) (r : Raw) (F : ℍ ≃ₜ ℍ),
      (∀ j, E (referenceCentre P₁ j) = marked hr j) ∧
      (∀ j, ∀ᶠ w in 𝓝 (referenceCentre P₁ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w) ∧
      Equivariant hr F r ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R₁) ∘ F.symm) := by
  obtain ⟨E, h⟩ := matched hr C _ P₁ (actualWPPants 0 n hr)
  obtain ⟨r, F, he, hf, _⟩ := based hr C E (fun j => (h j).1) (fun j => (h j).2.1)
  exact ⟨E, r, F, fun j => (h j).1, fun j => (h j).2.1, he, hf⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
