import Papers.WP.Proof.Analysis.HarmonicStrongRatio
import Mathlib.Analysis.Calculus.Taylor
/-! The global real cosine fourth-order remainder needed for the actual law.
A cubic Taylor polynomial has no odd real coefficients; Mathlib's proved
Taylor bound suffices, without any asymptotic input. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis Set

lemma real_cosine_fourth_bound (x:ℝ) :
    |Real.cos x-(1-x^2/2)|≤|x|^4/6 := by
  by_cases hx:x=0
  · simp [hx]
  have hp : 0 < |x| := abs_pos.mpr hx
  have hzero : (0:ℝ)∈Icc 0 |x| := ⟨le_rfl,hp.le⟩
  have hd : ∀y∈Icc (0:ℝ) |x|,
      ‖iteratedDerivWithin 4 Real.cos (Icc 0 |x|) y‖≤1 := by
    intro y hy
    rw [Real.iteratedDerivWithin_cos_Icc 4 hp hy,Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one _ _
  have he := taylor_mean_remainder_bound (n:=3) hp.le Real.contDiff_cos.contDiffOn
    (show |x|∈Icc (0:ℝ) |x| from ⟨hp.le,le_rfl⟩) hd
  have hpoly : taylorWithinEval Real.cos 3 (Icc 0 |x|) 0 |x|=1-|x|^2/2 := by
    rw [taylor_within_apply]
    simp_rw [Real.iteratedDerivWithin_cos_Icc _ hp hzero]
    norm_num [Finset.sum_range_succ,iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin]
    ring

  rw [hpoly] at he
  norm_num [Real.norm_eq_abs,Real.cos_abs,sq_abs] at he
  exact he

end WP.V5.FoundationsHarmonicGaussianProof
