import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiscrete

/-! A global plane coordinate agreeing with the complex coordinate above a horizontal line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

private def down (d t : ℝ) := if d ≤ t then t else d + (Real.log t - Real.log d)
private def up (d t : ℝ) := if d ≤ t then t else Real.exp (Real.log d + (t - d))

variable {d : ℝ} (h : 0 < d)

include h in
private theorem up_pos (t : ℝ) : 0 < up d t := by
  unfold up
  split
  · exact h.trans_le ‹_›
  · exact Real.exp_pos _

private theorem up_down (t : ℝ) (ht : 0 < t) : up d (down d t) = t := by
  by_cases he : d ≤ t
  · simp [up, down, he]
  have hl := Real.log_lt_log ht (lt_of_not_ge he)
  have hs : ¬ d ≤ down d t := by rw [down, ite_eq_right he]; linarith
  rw [up, ite_eq_right hs, down, ite_eq_right he, add_sub_cancel_left,
    add_comm, sub_add_cancel, Real.exp_log ht]

include h in
private theorem down_up (t : ℝ) : down d (up d t) = t := by
  by_cases he : d ≤ t
  · simp [up, down, he]
  have hs : ¬ d ≤ up d t := by
    rw [up, ite_eq_right he, not_le, ← Real.log_lt_log_iff (Real.exp_pos _) h, Real.log_exp]
    linarith
  rw [down, ite_eq_right hs, up, ite_eq_right he, Real.log_exp, add_sub_cancel_left]
  ring

def flatten : ℍ ≃ₜ ℂ where
  toFun z := ⟨z.re, down d z.im⟩
  invFun w := ⟨⟨w.re, up d w.im⟩, up_pos h w.im⟩
  left_inv z := UpperHalfPlane.ext (Complex.ext rfl (up_down z.im z.im_pos))
  right_inv w := Complex.ext rfl (down_up h w.im)
  continuous_toFun := by
    have hu : Continuous (fun z : ℍ => down d z.im) := by
      apply continuous_if_le continuous_const UpperHalfPlane.continuous_im
      · exact UpperHalfPlane.continuous_im.continuousOn
      · exact (continuous_const.add
          ((UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero)).sub continuous_const)
          ).continuousOn
      · intro x hx
        simp [hx]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (UpperHalfPlane.continuous_re.prodMk hu)
  continuous_invFun := by
    have hu : Continuous (fun z : ℂ => up d z.im) := by
      apply continuous_if_le continuous_const Complex.continuous_im
      · exact Complex.continuous_im.continuousOn
      · exact (Real.continuous_exp.comp
          (continuous_const.add (Complex.continuous_im.sub continuous_const))).continuousOn
      · intro x hx
        change d = x.im at hx
        rw [← hx, sub_self, add_zero, Real.exp_log h]
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk hu)

theorem flatten_smooth {z : ℍ} (hz : d < z.im) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (flatten h) z := by
  apply (UpperHalfPlane.contMDiff_coe z).congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.continuous_im.continuousAt.eventually (lt_mem_nhds hz)]
    with w hw
  exact Complex.ext rfl (ite_eq_left (le_of_lt hw))

theorem flatten_inverse {z : ℍ} (hz : d < z.im) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (flatten h).symm (flatten h z) := by
  have he : flatten h z = (z : ℂ) := Complex.ext rfl (ite_eq_left hz.le)
  rw [he]
  apply (UpperHalfPlane.contMDiffAt_ofComplex z.im_pos).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (h.trans hw)]
  exact UpperHalfPlane.ext (Complex.ext rfl (ite_eq_left (le_of_lt hw)))

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
