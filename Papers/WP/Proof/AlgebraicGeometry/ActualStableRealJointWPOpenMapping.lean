import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenImage
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenRegular
/-! Local openness of an equidimensional differentiable map with discrete fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory Module ContinuousLinearMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree

variable {r : ℕ}
local notation "E" => Fin r → ℝ


local notation "V" => Fin (r + 1) → ℝ
local notation "b" => Pi.basisFun ℝ (Fin (r + 1))

theorem image_local (f : V → V) (x : V)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y ∧ 0 ≤ (fderiv ℝ f y).det ∧
      ∀ᶠ z in 𝓝[≠] y, f z ≠ f y) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g,hg,hc,he⟩ := localization (hf.mono fun _ h => h.1)
  have hm := full_rank f x (hf.mono fun _ h => ⟨h.1,h.2.2⟩)
  have hs : ∃ᶠ y in 𝓝 x, (fderiv ℝ g y).det ≠ 0 :=
    (hm.and_eventually he.fderiv).mono fun y h => h.2 ▸ h.1
  have hi : ∀ᶠ y in 𝓝 x, y ≠ x → f y ≠ f x :=
    eventually_nhdsWithin_iff.mp hf.self_of_nhds.2.2
  refine le_antisymm hf.self_of_nhds.1.continuousAt ?_
  intro s h
  have hw : ∀ᶠ y in 𝓝 x, g y ∈ s ∧ 0 ≤ (fderiv ℝ g y).det ∧ (y ≠ x → g y ≠ g x) := by
    filter_upwards [mem_map.mp h,hf,he,he.fderiv (𝕜 := ℝ),hi] with y hy hd hv hb hu
    rw [← hv,← hb,← he.eq_of_nhds]
    exact ⟨hy,hd.2.1,hu⟩
  obtain ⟨δ,hδ,hball⟩ := nhds_basis_closedBall.mem_iff.mp hw
  have ht : g x ∉ g '' frontier (closedBall x δ) := by
    rw [frontier_closedBall _ hδ.ne']
    rintro ⟨z,hz,hzx⟩
    exact (hball (sphere_subset_closedBall hz)).2.2
      (fun h => hδ.ne' ((mem_sphere.mp hz).symm.trans (by rw [h,dist_self]))) hzx
  rw [he.eq_of_nhds]
  apply mem_of_superset (image_nhds (isCompact_closedBall x δ) (closedBall_mem_nhds x hδ)
    hg hc (fun y hy => (hball hy).2.1) hs ht)
  rintro _ ⟨y,hy,rfl⟩
  exact (hball hy).1

theorem _root_.WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.open_mapping
    {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y ∧ 0 ≤ (fderiv ℝ f y).det ∧
      ∀ᶠ z in 𝓝[≠] y, f z ≠ f y) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  cases n with
  | succ r => exact image_local f x hf
  | zero =>
    refine le_antisymm hf.self_of_nhds.1.continuousAt ?_
    intro s h
    have ht : x ∈ f ⁻¹' s := mem_of_mem_nhds h
    change f x ∈ s at ht
    filter_upwards with z
    rwa [Subsingleton.elim z (f x)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
