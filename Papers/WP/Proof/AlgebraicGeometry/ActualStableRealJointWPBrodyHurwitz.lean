import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyJoint

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {L : Filter I} {F : I → ℂ → ℂ} {U : Set ℂ} {f : ℂ → ℂ}

open Set

theorem avoid_zero [L.NeBot] (ho : IsOpen U)
    (h : ∀ z ∈ U, Tendsto (fun p : I × ℂ => F p.1 p.2) (L ×ˢ 𝓝 z) (𝓝 (f z)))
    (hd : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ y ∈ U, F i y ≠ 0)
    {z : ℂ} (hz : z ∈ U) (he : f z = 0) :
    ∀ᶠ w in 𝓝 z, f w = 0 := by
  have hu := uniformly ho h
  have hf := hu.differentiableOn (hd.mono fun _ hi => hi.1) ho
  rcases (hf.analyticAt (ho.mem_nhds hz)).eventually_eq_zero_or_eventually_ne_zero with ha | ha
  · exact ha
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hz) (show {w | w ≠ z → f w ≠ 0} ∈ 𝓝 z from
      eventually_nhdsWithin_iff.mp ha))
  let s := r / 2
  have hs : 0 < s := by unfold s; positivity
  have hm : closedBall z s ⊆ U := fun _ hw =>
    (hr' (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by unfold s; linarith)))).1
  have hs' : sphere z s ⊆ U := sphere_subset_closedBall.trans hm
  obtain ⟨y,hy,hy'⟩ := (isCompact_sphere z s).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hs.le) (hf.continuousOn.norm.mono hs')
  have hpos : 0 < ‖f y‖ := by
    apply norm_pos_iff.mpr
    exact (hr' (mem_ball.mpr ((mem_sphere.mp hy).trans_lt
      (by unfold s; linarith)))).2 (ne_of_mem_sphere hy hs.ne')
  have hu' := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hu _ hm
    (isCompact_closedBall z s)
  obtain ⟨i,⟨hi,hn⟩,hi'⟩ := (hd.and (Metric.tendstoUniformlyOn_iff.mp hu' (‖f y‖ / 2)
    (by positivity))).exists
  let a := ‖f y‖ / 2
  have hl (w : ℂ) (hw : w ∈ frontier (ball z s)) : ‖(F i w)⁻¹‖ ≤ a⁻¹ := by
    rw [frontier_ball z hs.ne'] at hw
    rw [norm_inv]
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by dsimp [a]; positivity)
    have hu₁ : ‖f y‖ ≤ ‖f w‖ := hy' hw
    have hu₂ := hi' w (sphere_subset_closedBall hw)
    dsimp [a]
    rw [dist_eq_norm] at hu₂
    linarith [norm_sub_norm_le (f w) (F i w)]
  have ht := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := z) (r := s)) ((hi.inv hn).diffContOnCl_ball hm)
    hl (subset_closure (mem_ball_self hs))
  have hh := hi' z (mem_closedBall_self hs.le)
  rw [he,dist_zero_left] at hh
  change ‖(F i z)⁻¹‖ ≤ a⁻¹ at ht
  rw [norm_inv,← one_div,← one_div] at ht
  exact (not_lt_of_ge ht (one_div_lt_one_div_of_lt (norm_pos_iff.mpr (hn z hz)) hh)) |>.elim

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
