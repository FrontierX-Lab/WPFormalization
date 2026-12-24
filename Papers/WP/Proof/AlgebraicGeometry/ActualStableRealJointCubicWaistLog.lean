import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralAffineLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarSchwarz
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyOscillation

/-! Local logarithmic derivatives of a nonzero holomorphic marking displacement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

theorem waist_log_lift {U : Set ℂ} (ho : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hg : ContinuousOn g U)
    (he : ∀ y ∈ U, Complex.exp (g y) = f y) (hz : z ∈ U) :
    HasDerivAt g (deriv f z / f z) z := by
  have hc := hg.continuousAt (ho.mem_nhds hz)
  have hi : ContinuousAt (fun y => (g y - g z).im) z :=
    Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)
  have hm : (g z - g z).im ∈ Ioo (-π) π := by
    simpa using (show (0 : ℝ) ∈ Ioo (-π) π from ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩)
  have hn : f z ≠ 0 := (he z hz).symm.trans_ne (Complex.exp_ne_zero _)
  have h : g =ᶠ[𝓝 z] fun y => Complex.log (f y / f z) + g z := by
    filter_upwards [ho.mem_nhds hz,hi.eventually (isOpen_Ioo.mem_nhds hm)] with y hy hs
    rw [← he y hy,← he z hz,← Complex.exp_sub,Complex.log_exp hs.1 hs.2.le,sub_add_cancel]
  have hd := (hf.differentiableAt (ho.mem_nhds hz)).hasDerivAt.div_const (f z)
  have hh : f z / f z ∈ Complex.slitPlane := by rw [div_self hn]; simp
  have hu := (hd.clog hh).add_const (g z)
  rw [div_self hn,div_one] at hu
  exact hu.congr_of_eventuallyEq h

theorem waist_log_branch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball z r))
    (hn : ∀ w ∈ ball z r, f w ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧
      ∀ w ∈ ball z r, Complex.exp (g w) = f w ∧
        deriv g w = deriv f w / f w ∧ (g w).re = Real.log ‖f w‖ := by
  obtain ⟨g,hg,he⟩ := Sphere.logarithm_ball hr hf.continuousOn hn
  have hd := fun w (hw : w ∈ ball z r) => waist_log_lift isOpen_ball hf hg he hw
  refine ⟨g,fun w hw => (hd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => ⟨he w hw,(hd w hw).deriv,?_⟩⟩
  rw [← he w hw,Complex.norm_exp,Real.log_exp]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
