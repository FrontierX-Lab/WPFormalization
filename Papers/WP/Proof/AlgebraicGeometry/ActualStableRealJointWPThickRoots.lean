import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFraction

/-! A logarithmic derivative bound with the zeros and poles excluded. -/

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
namespace Sphere

variable {m n : ℕ} {h : 2 < 2 * 0 + m} {k : 2 < 2 * 0 + n}
    {C : StableMarkedCurveFamily G₀ 0 m} [Smooth C.prestable.projection]
    {B : StableMarkedCurveFamily G₀ 0 n} [Smooth B.prestable.projection]
    (e : Surface h C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface k B)



theorem affine_radius {r : ℝ} (hr : 0 < r) {w a b : ℂ}
    (h₀ : ∀ z ∈ ball w r, a * z + b ≠ 0) :
    ‖a / (a * w + b)‖ ≤ 1 / r := by
  by_cases ha : a = 0
  · rw [ha,zero_div,norm_zero]
    positivity
  let t := -b / a
  have ht : r ≤ ‖w - t‖ := by
    rw [← dist_eq_norm, dist_comm]
    refine le_of_not_gt fun hv => h₀ t hv ?_
    unfold t
    field_simp
    ring
  have he : a / (a * w + b) = 1 / (w - t) := by
    have h : a * w + b ≠ 0 := h₀ _ (mem_ball_self hr)
    have hh : w - t ≠ 0 := norm_pos_iff.mp (hr.trans_le ht)
    rw [div_eq_div_iff h hh]
    unfold t
    field_simp
    ring
  rw [he,norm_div,norm_one]
  exact one_div_le_one_div_of_le hr ht

theorem quotient_radius {r : ℝ} (hr : 0 < r) {w a b c d : ℂ}
    {f : ℂ → ℂ} (hd : DifferentiableAt ℂ f w)
    (h : ∀ z ∈ ball w r, c * z + d ≠ 0 ∧ f z ≠ 0 ∧
      f z * (c * z + d) = a * z + b) :
    ‖deriv f w / f w‖ ≤ 2 / r := by
  have ha := affine_radius (a := a) (b := b) (w := w) hr (fun z hz => by
    obtain ⟨h₁,h₂,h₃⟩ := h z hz
    rw [← h₃]
    exact mul_ne_zero h₂ h₁)
  have hc := affine_radius hr (fun z hz => (h z hz).1)
  have he : (fun z => f z * (c * z + d)) =ᶠ[𝓝 w] (fun z => a * z + b) :=
    (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono fun z hz => (h z hz).2.2
  have h₁ := hd.hasDerivAt.mul (((hasDerivAt_id' w).const_mul c).add_const d)
  have h₂ := ((hasDerivAt_id' w).const_mul a).add_const b
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq he)
  simp only [mul_one] at h₃
  obtain ⟨hh,hf,he⟩ := h w (mem_ball_self hr)
  have hf' : deriv f w / f w = a / (a * w + b) - c / (c * w + d) := by
    rw [← he,← h₃]
    field_simp
    ring
  rw [hf',show 2 / r = 1 / r + 1 / r by ring]
  exact (norm_sub_le _ _).trans (add_le_add ha hc)

set_option maxHeartbeats 500000 in
-- Keep both coordinate systems on the very same trinion.
theorem trinion_radius {r : ℝ} (hr : 0 < r) {w : ℂ}
    (h₀ : ∀ z ∈ ball w r, e (loc h C false z) ≠ loc k B false 0 ∧
      e (loc h C false z) ≠ loc k B true 0) :
    ‖deriv (expression e false false) w / expression e false false w‖ ≤ 2 / r := by
  obtain ⟨a,b,c,d,h₁⟩ := fraction e
  refine quotient_radius (a := a) (b := b) (c := c) (d := d) hr
    (expression_diff e (j := false) (h₀ w (mem_ball_self hr)).2) ?_
  intro z hz
  obtain ⟨hn,he⟩ := h₁ z (h₀ z hz).2
  refine ⟨hn,?_,he⟩
  intro h'
  apply (h₀ z hz).1
  rw [← h']
  exact (expression_at e (j := false) (h₀ z hz).2).symm

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
