import Papers.WP.Proof.Local.NonsimpleFirstMean.Density
import Papers.WP.Proof.Spectral.Huang.ActualTestLinearity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
universe u v
open scoped Classical BigOperators
namespace WP.V5.NonsimpleLinearity
open WP.External.HyperbolicPacking WP.V5.OrbitalPartition WP.V5.HuangLinearity
open WP.V5.NonsimpleFirstMean
variable (B:BorderedGeometry.{u,v})

/-- Actual original finite primitive/all-positive-repetition statistic,
with its physical coefficient unchanged. No source law is a premise. -/
theorem nonsimple_zero (T:ℝ):nonsimpleOrbital B 0 T=0:=by
  simp only [nonsimpleOrbital,Pi.zero_apply,mul_zero,zero_div,Finset.sum_const_zero]

theorem nonsimple_add (f g:ℝ→ℝ)(T:ℝ):
    nonsimpleOrbital B (f+g) T=nonsimpleOrbital B f T+nonsimpleOrbital B g T:=by
  simp only [nonsimpleOrbital,Pi.add_apply,mul_add,add_div,Finset.sum_add_distrib]

theorem nonsimple_sub (f g:ℝ→ℝ)(T:ℝ):
    nonsimpleOrbital B (f-g) T=nonsimpleOrbital B f T-nonsimpleOrbital B g T:=by
  simp only [nonsimpleOrbital,Pi.sub_apply,mul_sub,sub_div,Finset.sum_sub_distrib]

theorem nonsimple_smul (c:ℝ)(f:ℝ→ℝ)(T:ℝ):
    nonsimpleOrbital B (c • f) T=c*nonsimpleOrbital B f T:=by
  unfold nonsimpleOrbital
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro gamma _hg
  apply Finset.sum_congr rfl
  intro nu _hn
  ring

theorem nonsimple_pos_sub_neg (f:ℝ→ℝ)(T:ℝ):
    nonsimpleOrbital B f T=
      nonsimpleOrbital B (fun x=>max (f x) 0) T-
      nonsimpleOrbital B (fun x=>max (-f x) 0) T:=by
  exact (congrArg (fun h=>nonsimpleOrbital B h T) (test_eq_pos_sub_neg f)).trans
    (nonsimple_sub B _ _ T)

theorem nonsimple_abs_pos_add_neg (f:ℝ→ℝ)(T:ℝ):
    nonsimpleOrbital B (fun x=>|f x|) T=
      nonsimpleOrbital B (fun x=>max (f x) 0) T+
      nonsimpleOrbital B (fun x=>max (-f x) 0) T:=by
  exact (congrArg (fun h=>nonsimpleOrbital B h T) (abs_eq_pos_add_neg f)).trans
    (nonsimple_add B _ _ T)

/-- The true absolute-test majorant, with the SAME T and every positive
repetition retained, follows from actual finite-sum positivity. -/
theorem nonsimple_abs_le (f:ℝ→ℝ)(T:ℝ):
    |nonsimpleOrbital B f T|≤nonsimpleOrbital B (fun x=>|f x|) T:=by
  rw [nonsimple_pos_sub_neg B f T,nonsimple_abs_pos_add_neg B f T]
  have hp:=original_nonsimple_nonnegative B (fun x=>max (f x) 0) T (fun x=>le_max_right _ _)
  have hn:=original_nonsimple_nonnegative B (fun x=>max (-f x) 0) T (fun x=>le_max_right _ _)
  apply abs_le.mpr
  constructor <;> linarith

end WP.V5.NonsimpleLinearity
