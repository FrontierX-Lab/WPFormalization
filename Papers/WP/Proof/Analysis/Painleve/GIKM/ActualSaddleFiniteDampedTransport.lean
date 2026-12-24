import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

/-! The finite central segment permits transport of a recessive spectral column with uniform cost. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set
open scoped ComplexConjugate

private theorem complex_normSq_hasDerivAt_real {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have hR : HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hI : HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hEq : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
    funext s
    rw [Complex.sq_norm, normSq_apply, ← sq, ← sq]
  rw [hEq]
  apply ((hR.pow 2).add (hI.pow 2)).congr_deriv
  change 2 * (f t).re ^ 1 * f'.re + 2 * (f t).im ^ 1 * f'.im = _
  rw [pow_one, pow_one, mul_re, conj_re, conj_im]
  ring

private lemma complex_re_conj_triple_le {z w b : ℂ} {K : ℝ} (h : ‖b‖ ≤ K) :
    (conj z * (b * w)).re ≤ K * ‖z‖ * ‖w‖ := by
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_conj]
  have hL := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg w))
    (norm_nonneg z)
  convert hL using 1 <;> ring

/-- A dissipative diagonal may have any size while the original finite transport has a uniform bound. -/
theorem saddle_finite_damped_column_energy {u v a b c d γ : ℝ → ℂ} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt u (a t * u t + b t * v t) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt v (-2 * γ t * v t + c t * u t + d t * v t) t)
    (hγ : ∀ t ∈ Icc 0 T, 0 ≤ (γ t).re)
    (hB : ∀ t ∈ Icc 0 T, ‖a t‖ ≤ K ∧ ‖b t‖ ≤ K ∧ ‖c t‖ ≤ K ∧ ‖d t‖ ≤ K) :
    ‖u T‖ ^ 2 + ‖v T‖ ^ 2 ≤ Real.exp (4 * K * T) * (‖u 0‖ ^ 2 + ‖v 0‖ ^ 2) := by
  let E (t : ℝ) := ‖u t‖ ^ 2 + ‖v t‖ ^ 2
  let F (t : ℝ) := Real.exp (-(4 * K) * t) * E t
  let V (t : ℝ) := 2 * (conj (u t) * (a t * u t + b t * v t)).re +
    2 * (conj (v t) * (-2 * γ t * v t + c t * u t + d t * v t)).re
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt E (V t) t :=
    (complex_normSq_hasDerivAt_real (hU t ht)).add (complex_normSq_hasDerivAt_real (hV t ht))
  have hV_le (t : ℝ) (ht : t ∈ Icc 0 T) : V t ≤ 4 * K * E t := by
    obtain ⟨ha, hb, hc, hd⟩ := hB t ht
    have hA := complex_re_conj_triple_le (z := u t) (w := u t) ha
    have hB' := complex_re_conj_triple_le (z := u t) (w := v t) hb
    have hC := complex_re_conj_triple_le (z := v t) (w := u t) hc
    have hD := complex_re_conj_triple_le (z := v t) (w := v t) hd
    have hDamp : (conj (v t) * (-2 * γ t * v t)).re ≤ 0 := by
      rw [show conj (v t) * (-2 * γ t * v t) = -2 * γ t * (v t * conj (v t)) by ring,
        mul_conj]
      simp only [mul_re, mul_im, neg_re, neg_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
        zero_mul, mul_zero, sub_zero, zero_add, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hγ t ht]) (normSq_nonneg _)
    have hCross := mul_nonneg hK (sq_nonneg (‖u t‖ - ‖v t‖))
    dsimp only [V, E]
    simp only [mul_add, add_re]
    nlinarith only [hA, hB', hC, hD, hDamp, hCross]
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt F (Real.exp (-(4 * K) * t) * (V t - 4 * K * E t)) t := by
    have hA := ((hasDerivAt_id t).const_mul (-(4 * K))).exp
    apply (hA.mul (hE t ht)).congr_deriv
    simp only [id_eq]
    ring
  have hAnti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      exact (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hMem := interior_subset ht
      rw [(hF t hMem).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hV_le t hMem))
  have hCmp := hAnti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hCmp' : Real.exp (-(4 * K * T)) * E T ≤ E 0 := by
    simpa only [F, neg_mul, mul_zero, neg_zero, Real.exp_zero, one_mul] using hCmp
  have h := mul_le_mul_of_nonneg_left hCmp' (Real.exp_pos (4 * K * T)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  exact h

end WP.Analysis.PainleveKapaevSaddleActual
