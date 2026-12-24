import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianPositive

/-! A positively oriented local coordinate cannot reverse either axis while preserving the other. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped unitInterval

private theorem combo_ne {x y : ℝ} (t : I) (h : 0 < x * y) :
    (1-(t:ℝ))*x + (t:ℝ)*y ≠ 0 := by
  have ht := t.property
  rcases lt_or_eq_of_le ht.1 with h0 | h0
  · rcases mul_pos_iff.mp h with h' | h'
    · exact ne_of_gt (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) h'.1.le) (mul_pos h0 h'.2))
    · exact ne_of_lt (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h'.1.le)
        (mul_neg_of_pos_of_neg h0 h'.2))
  · rw [←h0]
    simpa using left_ne_zero_of_mul (ne_of_gt h)

theorem turn_same {f g : Circle → ℂ} {hf : Continuous f} {hg : Continuous g}
    {hn : ∀ z, f z ≠ 0} {hm : ∀ z, g z ≠ 0}
    (h : ∀ z, 0 < (f z).re * (g z).re ∨ 0 < (f z).im * (g z).im) :
    turn f hf hn = turn g hg hm := by
  let F (p : I × Circle) := (1-(p.1:ℝ)) • f p.2 + (p.1:ℝ) • g p.2
  apply turn_homotopy F (by dsimp only [F]; fun_prop) _ (by simp [F]) (by simp [F])
  intro p he
  dsimp only [F] at he
  rcases h p.2 with hr | hi
  · exact combo_ne p.1 hr (by simpa using congrArg Complex.re he)
  · exact combo_ne p.1 hi (by simpa using congrArg Complex.im he)

theorem not_opposite {f : ℂ → ℂ} (hf : positive f) (h0 : f 0 = 0)
    {s : ℝ} (hs : s ≠ 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      0 < (f z).re * z.re * s ∨ (f z).im * z.im * s < 0) : False := by
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨r,⟨hc,hn,ht⟩,hr⟩ := (hf.and (Ioo_mem_nhdsGT hε)).exists
  have hn' : (↑(s*r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hr.1.ne')
  have hu := (turn_scale (Complex.continuous_conj.comp continuous_subtype_val)
    (f := fun z : Circle => conj (z : ℂ)) (fun _ => by simp) hn').trans turn_conj
  have hm : ∀ z : Circle,
      0 < (f (z * (r:ℂ)) - f 0).re * (conj (z:ℂ) * ↑(s*r)).re ∨
      0 < (f (z * (r:ℂ)) - f 0).im * (conj (z:ℂ) * ↑(s*r)).im := by
    intro z
    have hz : dist ((z:ℂ) * r) 0 < ε := by
      simpa [norm_mul, Real.norm_of_nonneg hr.1.le] using hr.2
    have h := hε' hz (mul_ne_zero z.coe_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne'))
    rw [h0, sub_zero]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, sub_zero] at h ⊢
    rcases h with h | h
    · left
      linarith
    · right
      linarith
  have hw : (1 : ℤ) = -1 := ht.symm.trans ((turn_same hm).trans hu)
  norm_num at hw

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
