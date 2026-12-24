import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueSheets

/-! A local smooth scalar with the required affine transformation law. -/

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

theorem Sheets.local_scalar (h : Sheets D δ p)
    (hj : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (J g) z)
    (hc : ∀ g k z, z ∈ D → J (g * k) z = J g (δ k z) + J k z)
    {s : Set ℂ} (hs : IsOpen s) (hd : s ⊆ D) (hp : InjOn p s) :
    ∃ f : ℂ → ℝ, ∀ z ∈ D, p z ∈ p '' s →
      ContDiffAt ℝ ∞ f z ∧ ∀ g, f (δ g z) = J g z + f z := by
  obtain ⟨a, ha⟩ := h.label hs hd hp
  refine ⟨fun z => J (a z) (δ (a z)⁻¹ z), fun z hz h' => ?_⟩
  obtain ⟨hl, _, he⟩ := ha z hz h'
  constructor
  · apply ((hj (a z) _ (h.inside (a z)⁻¹ z)).comp z
      (h.smooth (a z)⁻¹ z hz)).congr_of_eventuallyEq
    filter_upwards [hl] with y hy
    simp only [comp_apply, hy]
  intro g
  dsimp only
  rw [he g, mul_inv_rev, h.mul, ← h.mul g⁻¹ g, inv_mul_cancel, h.one _ hz,
    hc _ _ _ (h.inside _ _), ← h.mul, mul_inv_cancel, h.one _ hz]

end Lift
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
