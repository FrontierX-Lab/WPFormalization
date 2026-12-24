import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic

/-! Meromorphic uniqueness at each boundary point from the original
right-half-plane germ, without a boundary pole assumption. -/

noncomputable section
set_option autoImplicit false

open Filter Set Metric
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- Every punctured neighborhood of a critical parameter contains a point
in the nonreal right side if the parameter has nonzero imaginary part. -/
theorem exists_right_nonreal_of_eventually_punctured {s : ℂ}
    (hRe : s.re=1/2) (hIm : s.im≠0) {P : ℂ → Prop}
    (hP : ∀ᶠ z in 𝓝[≠] s, P z) : ∃ z : ℂ, 1/2<z.re ∧ z.im≠0 ∧ P z := by
  have hLocal := eventually_nhdsWithin_iff.mp hP
  obtain ⟨ε,hε,hBall⟩ := eventually_nhds_iff_ball.mp hLocal
  let z := s+((ε/2 : ℝ):ℂ)
  have hZRe : z.re=1/2+ε/2 := by simp [z,hRe,Complex.add_re]
  have hZIm : z.im=s.im := by simp [z,Complex.add_im]
  have hZ : z∈ball s ε := by
    rw [mem_ball,show dist z s=|ε/2| from ?_,abs_of_pos (half_pos hε)]
    · linarith
    · simp [z,dist_eq_norm,Complex.norm_real,Real.norm_eq_abs,abs_div]
  have hNe : z≠s := by
    intro h
    have he := congrArg Complex.re h
    rw [hZRe,hRe] at he
    linarith
  refine ⟨z, by linarith [hZRe], hZIm ▸ hIm,?_⟩
  exact hBall z hZ (by simpa only [mem_compl_iff,mem_singleton_iff] using hNe)

/-- Two meromorphic germs agreeing on the right side agree on a full
punctured neighborhood of the boundary point. -/
theorem meromorphic_right_germ_unique {s : ℂ} (hRe : s.re=1/2) (hIm : s.im≠0)
    (f g : ℂ→ℂ) (hf : MeromorphicAt f s) (hg : MeromorphicAt g s)
    (hEq : ∀ᶠ z in 𝓝[≠] s, 1/2<z.re → z.im≠0 → f z=g z) :
    f=ᶠ[𝓝[≠] s] g := by
  rcases (hf.fun_sub hg).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h.mono fun z hz => sub_eq_zero.mp hz
  · obtain ⟨z,hz,hI,he,hn⟩ := exists_right_nonreal_of_eventually_punctured hRe hIm (hEq.and h)
    exact False.elim (hn (sub_eq_zero.mpr (he hz hI)))

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
