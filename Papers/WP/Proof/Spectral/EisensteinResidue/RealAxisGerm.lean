import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

/-! A meromorphic germ agreeing on nearby nonreal parameters has the same
punctured germ at an original real spectral value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

theorem upper_imaginary_segment_tendsto (v : ℝ) :
    Tendsto (fun t : ℝ => (v:ℂ)+(t:ℂ)*Complex.I) (𝓝[>] (0:ℝ)) (𝓝[≠] (v:ℂ)) := by
  let γ (t : ℝ) := (v:ℂ)+(t:ℂ)*Complex.I
  have hC : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h0 : γ 0=(v:ℂ) := by simp [γ]
  apply tendsto_nhdsWithin_iff.mpr
  have hT : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (v:ℂ)) := by
    rw [←h0]
    exact hC.continuousAt.continuousWithinAt
  refine ⟨hT,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro h
  have hI := congrArg Complex.im h
  simp only [γ,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,
    Complex.I_im,mul_one,mul_zero,add_zero,zero_add] at hI
  exact (ne_of_gt ht) hI

/-- Meromorphic continuation across a chosen real parameter can be checked
using the genuine nonreal right resolvent values arbitrarily near it. -/
theorem real_axis_meromorphic_germ_eq_of_nonreal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (v : ℝ) (hf : MeromorphicAt f (v:ℂ)) (hg : MeromorphicAt g (v:ℂ))
    (h : ∀ᶠ z in 𝓝[≠] (v:ℂ), z.im≠0 → f z=g z) :
    f =ᶠ[𝓝[≠] (v:ℂ)] g := by
  rcases (hf.fun_sub hg).eventually_eq_zero_or_eventually_ne_zero with h₀|h₀
  · filter_upwards [h₀] with z hz
    exact sub_eq_zero.mp hz
  · exfalso
    have hT := upper_imaginary_segment_tendsto v
    have hBad : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), False := by
      filter_upwards [hT.eventually h,hT.eventually h₀,self_mem_nhdsWithin] with t ht hh hPos
      have hIm : ((v:ℂ)+(t:ℂ)*Complex.I).im≠0 := by
        simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,
          Complex.I_im,mul_one,mul_zero,add_zero,zero_add] using (ne_of_gt hPos : t≠0)
      exact hh (sub_eq_zero.mpr (ht hIm))
    obtain ⟨_,hFalse⟩ := hBad.exists
    exact hFalse

#print axioms real_axis_meromorphic_germ_eq_of_nonreal

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
