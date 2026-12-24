import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspRim

/-! Uniform base estimates for a centered complete cusp family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

def Limited (a : E) (s r : ℝ) (u : E × ℂ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ ball a s, ∀ z ∈ D r, z ≠ 0 → ‖u (y, z)‖ ≤ B

def Varies (a : E) (s r : ℝ) (u : E × ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ ball a s, ∀ w ∈ ball a s, ∀ z ∈ D r, z ≠ 0 →
    ‖u (y, z) - u (w, z)‖ ≤ C * ‖y - w‖

def Regular (a : E) (s r : ℝ) (u : E × ℂ → ℝ) : Prop :=
  ∀ y ∈ closedBall a s, ∀ z ∈ D r, z ≠ 0 → ∀ᶠ p in 𝓝 (y, z), ContDiffAt ℝ ∞ u p

theorem Regular.rim [FiniteDimensional ℝ E] (hu : Regular a s r u) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ w ∈ K, ∀ z ∈ S r,
      ‖u (y, z) - u (w, z)‖ ≤ B * ‖y - w‖ := by
  have hf (p : E × ℂ) (hp : p ∈ closedBall a s ×ˢ S r) : ContDiffAt ℝ ∞ u p :=
    (hu _ hp.1 _ (sphere_subset_closedBall hp.2)
      (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hp.2).symm ▸ hr))).self_of_nhds
  have hc : ContinuousOn (fderiv ℝ u) (closedBall a s ×ˢ S r) :=
    fun p hp => ((hf p hp).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall a s).prod (isCompact_sphere (0 : ℂ) r)).exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro y hy w hw z hz
  let L := closedBall a s ×ˢ ({z} : Set ℂ)
  have hL : Convex ℝ L := (convex_closedBall _ _).prod (convex_singleton _)
  have hi : L ⊆ closedBall a s ×ˢ S r :=
    prod_mono Subset.rfl (singleton_subset_iff.mpr hz)
  have he := hL.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u) (C := max B 0)
    (fun p hp => (hf _ (hi hp)).differentiableAt (by simp))
    (fun p hp => (hB _ (hi hp)).trans (le_max_left _ _))
    (show (w, z) ∈ L from ⟨ball_subset_closedBall hw, rfl⟩)
    (show (y, z) ∈ L from ⟨ball_subset_closedBall hy, rfl⟩)
  simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    using he

theorem family_varies [FiniteDimensional ℝ E] (hr : 0 < r) (hu : Regular a s r u)
    (hc : ∀ y ∈ K, CompleteDisk r (fun z => u (y, z))) : Varies a s r u := by
  obtain ⟨B, hB, he⟩ := hu.rim hr
  exact ⟨B, hB, fun y hy w hw z hz _ => (hc y hy).variation (hc w hw)
    (mul_nonneg hB (norm_nonneg _)) (he y hy w hw) hz⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
