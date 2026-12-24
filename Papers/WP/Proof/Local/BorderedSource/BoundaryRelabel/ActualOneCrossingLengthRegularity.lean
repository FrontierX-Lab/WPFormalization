import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TwistTraceCriticalFibres
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The physical length of a true one-crossing word is regular off at
most one real twist, with continuous derivative on the whole fibre. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.BoundaryRelabelProposal

/-- An axial one-crossing exponential trace gives the actual smooth
physical length profile and a single possible critical twist. -/
theorem one_crossing_physical_length_fibre_regular
    (f : ℝ → ℝ) (a b : ℝ)
    (hTrace : ∀ t, 2 < |a * Real.exp (t / 2) + b * Real.exp (-(t / 2))|)
    (hF : ∀ t, f t = 2 * Real.arcosh (|a * Real.exp (t / 2) + b * Real.exp (-(t / 2))| / 2)) :
    ∃ d : ℝ → ℝ, (∀ t, HasDerivAt f (d t) t) ∧ Continuous d ∧ {t | d t = 0}.Subsingleton := by
  let T (t : ℝ) := a * Real.exp (t / 2) + b * Real.exp (-(t / 2))
  let v (t : ℝ) := |T t| / 2
  have hGap (t : ℝ) : 1 < v t := by
    change 1 < |T t| / 2
    linarith [show 2 < |T t| from hTrace t]
  have hNe (t : ℝ) : T t ≠ 0 := by
    intro hz
    have h := hTrace t
    change 2 < |T t| at h
    rw [hz, abs_zero] at h
    norm_num at h
  have hT : ContDiff ℝ 1 T := by
    unfold T
    fun_prop
  have hSmooth : ContDiff ℝ 1 f := by
    rw [show f = fun t => 2 * Real.arcosh (v t) from funext hF]
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hv : ContDiffAt ℝ 1 v t :=
      ((contDiffAt_abs (hNe t)).comp t hT.contDiffAt).div_const 2
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (2 : ℝ)) t).mul
      ((Real.contDiffAt_arcosh (hGap t)).comp t hv)
  refine ⟨deriv f, fun t => (hSmooth.differentiable_one t).hasDerivAt,
    hSmooth.continuous_deriv_one, ?_⟩
  have hB : a + b ≠ 0 := by
    simpa only [T, zero_div, neg_zero, Real.exp_zero, mul_one] using hNe 0
  have hCrit : {t : ℝ | deriv T t = 0}.Subsingleton := by
    simpa only [T, neg_div] using nonseparating_trace_critical_fibre_subsingleton a b hB
  apply hCrit.anti
  intro t ht
  have hdT : HasDerivAt T (deriv T t) t := (hT.differentiable_one t).hasDerivAt
  obtain ⟨s, hs, hAbs⟩ : ∃ s : ℝ, s ≠ 0 ∧ HasDerivAt (fun x : ℝ => |x|) s (T t) := by
    rcases lt_or_gt_of_ne (hNe t) with h | h
    · exact ⟨-1, by norm_num, hasDerivAt_abs_neg h⟩
    · exact ⟨1, one_ne_zero, hasDerivAt_abs_pos h⟩
  have hv := (hAbs.comp t hdT).div_const 2
  have hDeriv := ((Real.hasDerivAt_arcosh (hGap t)).comp t hv).const_mul 2
  change HasDerivAt (fun x => 2 * Real.arcosh (v x)) _ t at hDeriv
  rw [← show f = fun x => 2 * Real.arcosh (v x) from funext hF] at hDeriv
  change deriv f t = 0 at ht
  rw [hDeriv.deriv] at ht
  have hSq : 0 < (v t)^2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr (hGap t)) (by linarith [hGap t] : 0 < v t + 1)]
  have hRoot := inv_ne_zero (Real.sqrt_pos.mpr hSq).ne'
  by_contra hD
  have hScale := div_ne_zero (mul_ne_zero hs hD) (by norm_num : (2 : ℝ) ≠ 0)
  exact (mul_ne_zero (by norm_num) (mul_ne_zero hRoot hScale)) ht

end WP.V5.BoundaryRelabelProposal
