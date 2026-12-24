import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Descent through the exponential cover of an affine-periodic real function. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric
open scoped Topology Real


namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere


theorem scalar_descent {R c : ℝ} {D : ℂ → ℝ}
    (hj : ∀ v : ℂ, v.re < R → D (v + 2 * ↑π * Complex.I) = D v + c) :
    ∃ d : ℂ → ℝ, ∀ v : ℂ, v.re < R → d (Complex.exp v) = D v - c / (2 * π) * v.im := by
  let τ : ℂ := 2 * ↑π * Complex.I
  let F := fun v => D v - c / (2 * π) * v.im
  have h (v : ℂ) (hv : v.re < R) : F (v + τ) = F v := by
    have hτ : τ.im = 2 * π := by simp [τ,Complex.mul_im]
    unfold F
    rw [show D (v + τ) = _ from hj v hv,Complex.add_im,hτ]
    have hp := Real.pi_pos
    field_simp
    ring
  refine ⟨F ∘ Complex.log,fun v hv => ?_⟩
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero v))
  have ht (m : ℤ) : (v + m * τ).re < R := by
    simpa [τ,Complex.mul_re,Complex.mul_im] using hv
  change F (Complex.log (Complex.exp v)) = F v
  rw [hn]
  change F (v + n * τ) = F v
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,h _ (ht _),ih]
  | pred n ih =>
    have hm := h _ (ht (-n - 1))
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,add_assoc,sub_add_cancel] at hm
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul]
    exact hm.symm.trans ih

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
