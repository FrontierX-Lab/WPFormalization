import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalSheet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingProjected

/-! Uniformizing the retained marks preserves the developing map at the ordinary point. -/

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

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x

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
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
local notation "R₄" => actualWPReference 0 (qₙ + 3) h₄
local notation "P₄" => actualWPPeripheral 0 (qₙ + 3) h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
local notation "M₅" x:max => Surface h₅ x
local notation "Ref" => CompleteSurface (Subtype.val (R₄))
local notation "SL₂" => SL(2, ℝ)

local notation "Γ" r:max => linearGroup (markedImage r)
local notation "Pr" r:max => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ r)
local notation "Target" r:max => CompleteSurface (markedImage r)
local notation "Y₄" x:max => Surface h₄ (R₀ x)

def Based (E : Ref ≃ₜ M₅ C) : Prop :=
  (∀ j : Fin (qₙ + 3), E (referenceCentre P₄ j) = marked h₅ j.succ) ∧
  ∀ j, ∀ᶠ w in 𝓝 (referenceCentre P₄ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w

theorem based_exists : ∃ E : Ref ≃ₜ M₅ C, Based C E := by
  obtain ⟨E, hE⟩ := matched h₄ (R₀ C) _ P₄ (actualWPPants 0 (qₙ + 3) h₄)
  refine ⟨E.trans (unlabel C).symm, fun j => ?_, fun j => ?_⟩
  · rw [Homeomorph.trans_apply, (hE j).1]
    exact restore_mark C j
  filter_upwards [(hE j).2.1] with z hz using (restore_analytic C _).comp z hz

theorem based_project (E : Ref ≃ₜ M₅ C) (hE : Based C E) :
    ∃ (F : ℍ ≃ₜ ℍ) (r : Raw) (K : Y₄ C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Target r),
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R₄) ∘ F.symm) ∧
      (∀ j, K (marked h₄ j) = markedCentre r j) ∧
      ∀ z, K (forgetPoint C (E (referenceProjection R₄ z))) = oldPoint (Γ r) ((Pr r) (F z)) := by
  obtain ⟨ρ, F, he, ho, hf, hu⟩ := marking P₄ (by omega) E hE.2
  have h := marked_ends P₄ F hu
  let r : Raw := ⟨ρ, (actual_zero_mixedAdmissible_iff P₄ ρ).mpr (admissible P₄ ρ F he ho h)⟩
  have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞
      (((E.trans (unlabel C)) ∘ referenceProjection R₄) ∘ F.symm) :=
    (forget_analytic C).comp hf
  obtain ⟨K, hk, hp⟩ := projected_filling r (E.trans (unlabel C)) F he h hg
  refine ⟨F, r, K, hf, fun j => ?_, hp⟩
  have he' : (E.trans (unlabel C)) (referenceCentre P₄ j) = marked h₄ j := by
    rw [Homeomorph.trans_apply, hE.1]
    rfl
  rw [← he', hk]

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
