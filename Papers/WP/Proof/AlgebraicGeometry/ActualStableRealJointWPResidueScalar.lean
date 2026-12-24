import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueAverage

/-! A smooth affine primitive on a disk from the scalar deck cocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Lift

variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → ℂ} {J : G → ℂ → ℝ}

theorem Sheets.scalar (h : Sheets D δ p)
    (hj : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (J g) z)
    (hc : ∀ g k z, z ∈ D → J (g * k) z = J g (δ k z) + J k z) :
    ∃ f : ℂ → ℝ, (∀ z ∈ D, ContDiffAt ℝ ∞ f z) ∧
      ∀ g z, z ∈ D → f (δ g z) = J g z + f z := by
  obtain ⟨V, hv, hv'⟩ := h.cover
  choose f hf using fun i =>
    h.local_scalar hj hc (hv i).1 (hv i).2.1 (hv i).2.2
  obtain ⟨j, s, r, hr, ht⟩ := open_partition (h.image_open h.openSet (Subset.refl _))
    (fun i => p '' V i) (fun i => h.image_open (hv i).1 (hv i).2.1) hv'
  refine ⟨average r f (j ∘ p), ?_, ?_⟩
  · intro z hz
    have hb := (hr (p z) (mem_image_of_mem p hz)).1.comp z
      ((h.regular z hz).1.contDiffAt.restrict_scalars ℝ)
    exact smooth_average r f (j ∘ p) hb fun i hi => (hf i z hz (ht i _ hi)).1
  intro g z hz
  exact average_add r f (j ∘ p) (congrArg j (h.proj g hz))
    (hr _ (mem_image_of_mem p hz)).2 fun i hi => (hf i z hz (ht i _ hi)).2 g

end Lift
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
