import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePunctures
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceChange

/-! Analytic uniformization sends each genuine algebraic disk biholomorphically to its image. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable IsManifold
open Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.Representation

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable [Smooth C.prestable.projection]

theorem analytic_manifold : IsManifold 𝓘(ℂ) ω (Surface hr C) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨D, rfl⟩ := atlas_disk hr C he
  obtain ⟨E, rfl⟩ := atlas_disk hr C he'
  intro z hz
  exact (analytic_transition hr D E hz.1).contDiffAt.contDiffWithinAt

variable {C} {G : SurfaceGroup}

theorem uniformized_disk (e : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G)
    (D : Disk C.prestable.projection) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    Conformal G (e ∘ parametrization hr D) z := by
  let := analytic_manifold hr C
  let l := diskChart hr C D
  have h : l ∈ maximalAtlas 𝓘(ℂ) ω (Surface hr C) := subset_maximalAtlas (in_atlas hr C D)
  have ht : z ∈ l.target := hz
  have hd := contMDiffAt_symm_of_mem_maximalAtlas h ht
  have hi := contMDiffAt_of_mem_maximalAtlas h (l.map_target ht)
  refine ⟨(e.contMDiff _).comp z hd, l ∘ e.symm, ?_, ?_⟩
  · exact hi.comp_of_eq (e.symm.contMDiff _) (e.symm_apply_apply _)
  · filter_upwards [l.open_target.mem_nhds ht] with w hw
    change l (e.symm (e (l.symm w))) = w
    rw [e.symm_apply_apply, l.right_inv hw]

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
