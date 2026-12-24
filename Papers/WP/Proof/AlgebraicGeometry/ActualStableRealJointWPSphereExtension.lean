import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereBump

/-! Extend a local plane motion to the actual marked algebraic spheres. -/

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

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n)

namespace Sphere

open WP.Topology Set Physical.Holonomy.Goldman.Periods.Filling
variable (C D : StableMarkedCurveFamily G₀ 0 n)
  [Smooth C.prestable.projection] [Smooth D.prestable.projection]

theorem extend_plane (e : ℂ ≃ₜ ℂ) :
    ∃ H : Surface hr C ≃ₜ Surface hr D, H (loc hr C true 0) = loc hr D true 0 ∧
      ∀ z, H (loc hr C false z) = loc hr D false (e z) := by
  let p := loc hr C true 0
  let q := loc hr D true 0
  let A := (plane hr C).toHomeomorph
  let B := (plane hr D).toHomeomorph
  let J := A.trans (e.trans B.symm)
  have hA := connectedPunctureBasis_of_complex_charts (finite_singleton p)
    (fun x _ => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
  have hB := connectedPunctureBasis_of_complex_charts (finite_singleton q)
    (fun x _ => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
  obtain ⟨H, hH, he⟩ := homeomorph_extending_finite_punctures
    (finite_singleton p) (finite_singleton q) hA hB J
  refine ⟨H, Set.singleton_injective (by rwa [image_singleton] at he), fun z => ?_⟩
  have h := hH (A.symm z)
  change H (loc hr C false z) = loc hr D false (e (A (A.symm z))) at h
  rwa [A.apply_symm_apply] at h

theorem finite_germ (H : Surface hr C ≃ₜ Surface hr D) (g : ℂ → ℂ)
    (h : ∀ z, H (loc hr C false z) = loc hr D false (g z))
    (z : ℂ) (hz : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g z) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H (loc hr C false z) := by
  have he := hz.comp_of_eq (read_analytic hr C false z) (read_loc hr C false z)
  apply (((loc_analytic hr D false) _).comp _ he).congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.eventually_mem (loc_ne hr C z)] with x hx
  obtain ⟨u, rfl⟩ := (loc_range hr C false x).mpr hx
  simp only [Function.comp_apply, h, read_loc]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
