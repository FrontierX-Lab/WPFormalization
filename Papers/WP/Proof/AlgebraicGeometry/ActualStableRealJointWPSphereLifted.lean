import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereBased

/-! Each lifted motion gives a simultaneous uniformization and the measured disk solution. -/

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

variable (E : CompleteSurface (actualWPReference 0 n hr).val ≃ₜ Surface hr C) (F : ℍ ≃ₜ ℍ)
  (D : StableMarkedCurveFamily G₀ 0 n) [Smooth D.prestable.projection]

theorem endpoint (he : ∀ j : Fin n, E (referenceCentre P₁ j) = marked hr j)
    (hE : ∀ j : Fin n, ∀ᶠ w in 𝓝 (referenceCentre P₁ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E w)
    (b : ℍ) (J : Surface hr C ≃ₜ Surface hr D) (φ : ℂ → ℂ) (t : ℂ)
    (hJ : ∀ w, J (loc hr C false w) = loc hr D false (w + t * φ w))
    (hj : ∀ j : Fin n, J (marked hr j) = marked hr j ∧
      ∀ᶠ u in 𝓝 (marked hr j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ J u) :
    ∃ (r : Raw) (L : ℍ ≃ₜ ℍ), UniformizedBy hr D r ∧ Equivariant hr L r ∧
      LiftData (sheet hr C E F b.toSL2R) φ t
        (diskMove b.toSL2R (diskCenter F L b) F L) := by
  have he' (j : Fin n) : (E.trans J) (referenceCentre P₁ j) = marked hr j := by
    rw [Homeomorph.trans_apply, he, (hj j).1]
  have hE' (j : Fin n) : ∀ᶠ w in 𝓝 (referenceCentre P₁ j),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E.trans J) w := by
    have h := (hj j).2
    rw [← he j] at h
    filter_upwards [hE j, E.continuous.continuousAt.eventually h] with w hw hw'
    exact hw'.comp w hw
  obtain ⟨r, L, hL, hf, hu⟩ := based hr D (E.trans J) he' hE'
  exact ⟨r, L, hu, hL, lifts_motion hr P₁ C E F b.toSL2R D J L he φ t hJ
    (fun j => (hj j).1) hf b (UpperHalfPlane.toSL2R_smul_I b)⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
