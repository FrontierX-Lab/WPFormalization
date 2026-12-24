import Papers.WP.Proof.Coefficients.V5FixedGenusMarked.Elementary
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusPrimitiveData

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusTails
open WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.FixedGenusMarked

/-- The exact factorial normalization only needs the final coefficient type to
be stable. This includes the genuinely unstable planar p=0,1,2 series tails. -/
lemma eventual_stable_normalization (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p j : ℕ) (hs : Stable g (j + p)) :
    fixedGenusMarkedCoefficient P G g p j * xCritical^j /
        Real.rpow ((j : ℝ) + 1) ((5 * (g : ℝ) - 5) / 2 + p - 1) =
      (cuspVolume G g (j + p) / fixedGenusCuspScale g (j + p)) *
      (((j + p).factorial : ℝ) / ((j.factorial : ℝ) * ((j : ℝ) + 1)^p)) *
      Real.rpow (((j : ℝ) + 1 + p) / ((j : ℝ) + 1)) ((5 * (g : ℝ) - 7) / 2) /
      xCritical^p := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hjp : 0 < (j : ℝ) + 1 + p := by positivity
  have hx : xCritical ≠ 0 := Analysis.xCritical_pos_parameter.ne'
  have hpi : 2 * Real.pi^2 ≠ 0 := by positivity
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  have hfacp : ((j + p).factorial : ℝ) ≠ 0 := by positivity
  have hpow : Real.rpow ((j : ℝ) + 1) ((5 * (g : ℝ) - 7) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hj _).ne'
  have hpowp : Real.rpow ((j : ℝ) + 1 + p) ((5 * (g : ℝ) - 7) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hjp _).ne'
  have hexp : (5 * (g : ℝ) - 5) / 2 + p - 1 = (5 * (g : ℝ) - 7) / 2 + p := by ring
  simp only [Real.rpow_eq_pow] at hpow hpowp ⊢
  rw [fixedGenusMarkedCoefficient, ite_eq_left hs, hexp,
    Real.rpow_add_natCast hj.ne', Real.div_rpow hjp.le hj.le,
    fixedGenusCuspScale, Real.rpow_eq_pow, Nat.cast_add]
  have he : (j : ℝ) + p + 1 = (j : ℝ) + 1 + p := by ring
  rw [he, pow_add]
  field_simp


end WP.V5.Stage1.FixedGenusTails
