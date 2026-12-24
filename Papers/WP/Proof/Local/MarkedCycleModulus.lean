import Papers.WP.Proof.Local.MarkedCycleEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityMeshModulus

/-! Transfer an arbitrary modulus across the cut in a rotated path. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

theorem CyclePair.modulus {f g : C(I, ℝ)} {a : I} (h : CyclePair f g a)
    {d M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ u v : I, |(v : ℝ) - u| ≤ d → |f v - f u| ≤ M)
    (s t : I) (hst : (s : ℝ) ≤ t) (hd : (t : ℝ) - s ≤ d) :
    |g t - g s| ≤ 2 * M := by
  by_cases ht : (a : ℝ) + t ≤ 1
  · obtain ⟨u,hu,hs'⟩ := h.left s (by linarith)
    obtain ⟨v,hv,ht'⟩ := h.left t ht
    rw [hs',ht',sub_sub_sub_cancel_right]
    have he : (v : ℝ) - u = (t : ℝ) - s := by linarith
    exact (hf u v (by rw [he,abs_of_nonneg (sub_nonneg.mpr hst)]; exact hd)).trans (by linarith)
  obtain ⟨v,hv,ht'⟩ := h.right t (by linarith)
  by_cases hs : 1 ≤ (a : ℝ) + s
  · obtain ⟨u,hu,hs'⟩ := h.right s hs
    rw [hs',ht',add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    have hvu : (v : ℝ) - u = (t : ℝ) - s := by linarith
    exact (hf u v (by rw [hvu,abs_of_nonneg (sub_nonneg.mpr hst)]; exact hd)).trans (by linarith)
  obtain ⟨u,hu,hs'⟩ := h.left s (by linarith)
  have h₁ := hf u 1 (by
    change |(1:ℝ) - u| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr u.property.2)]
    linarith)
  have h₂ := hf 0 v (by
    change |(v:ℝ) - 0| ≤ _
    rw [sub_zero,abs_of_nonneg v.property.1]
    linarith)
  rw [ht',hs',show f v - f a + f 1 - (f u - f a) =
    (f 1 - f u) + (f v - f 0) by rw [h.1]; ring,two_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem CyclePair.mesh {f g : C(I, ℝ)} {a : I} (h : CyclePair f g a)
    {L : ℝ} (hL : 0 ≤ L) (hf : f ∈ actualMarkedArityMeshBounded L) :
    g ∈ actualMarkedArityMeshBounded (130 * L) := by
  intro k i hi
  have he := actualMarkedArityMesh_step hi
  refine (h.modulus (by positivity) (actualMarkedArityMesh_modulus hf hL k)
    _ _ ?_ ?_).trans (le_of_eq (by ring))
  · exact sub_nonneg.mp (he.symm ▸ by positivity)
  rw [he,one_div_pow,one_div]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
