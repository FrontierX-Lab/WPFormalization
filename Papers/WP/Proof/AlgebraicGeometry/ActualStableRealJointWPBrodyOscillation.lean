import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyRecenter

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {f : ℂ → ℂ} {z : ℂ} {r B : ℝ}

theorem oscillation (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball z (2 * r)))
    (hb : ∀ y ∈ ball z (2 * r), ‖f y‖ ≤ B) (w : ℂ) (hw : w ∈ ball z r) :
    dist (f w) (f z) ≤ B / r * dist w z := by
  have hs (p) (hp : p ∈ ball z r) : closedBall p r ⊆ ball z (2 * r) := by
    intro t ht
    rw [mem_closedBall] at ht
    rw [mem_ball] at hp ⊢
    linarith [dist_triangle t p z]
  rw [dist_eq_norm,dist_eq_norm]
  refine (convex_ball z r).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun p hp => hf.differentiableAt (isOpen_ball.mem_nhds
      (hs p hp (mem_closedBall_self hr.le)))) (fun p hp => ?_) (mem_ball_self hr) hw
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.diffContOnCl_ball (hs p hp))
    (fun t ht => hb _ (hs p hp (sphere_subset_closedBall ht)))

variable {I : Type} {L : Filter I} {F : I → ℂ → ℂ}

theorem joint (hr : 0 < r)
    (hf : ∀ᶠ i in L, DifferentiableOn ℂ (F i) (ball z (2 * r)) ∧
      ∀ y ∈ ball z (2 * r), ‖F i y‖ ≤ B)
    {c : ℂ} (hc : Tendsto (fun i => F i z) L (𝓝 c)) :
    Tendsto (fun p : I × ℂ => F p.1 p.2) (L ×ˢ 𝓝 z) (𝓝 c) := by
  have h : Tendsto (fun p : I × ℂ => B / r * dist p.2 z + dist (F p.1 z) c)
      (L ×ˢ 𝓝 z) (𝓝 0) := by
    simpa using ((tendsto_snd (f := L) (g := 𝓝 z)).dist
      (tendsto_const_nhds (x := z))).const_mul (B / r) |>.add
        ((hc.comp tendsto_fst).dist (tendsto_const_nhds (x := c)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds hε),tendsto_fst.eventually hf,
    tendsto_snd.eventually (ball_mem_nhds z hr)] with p hp h₁ h₂
  exact (dist_triangle _ (F p.1 z) _).trans_lt
    ((add_le_add_left (oscillation hr h₁.1 h₁.2 p.2 h₂) _).trans_lt hp)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
