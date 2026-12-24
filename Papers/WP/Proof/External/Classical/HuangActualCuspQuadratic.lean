import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.Targets
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.FullFirstCoefficient
import Mathlib.Tactic.ComputeDegree

/-! The degree-two first correction for the original source and expectation limit. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.Classical
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

theorem actual_source_first_correction_polynomiality {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) :
    ActualRadonTargets.actual_source_first_correction_polynomial_target G H A B W D := by
  intro f
  let c (n : ℕ) := huangCanonicalCoefficients G H A 1 n f
  let a := c 1 - c 0
  let b := (c 2 - 2 * c 1 + c 0) / 2
  let p : Polynomial ℝ := Polynomial.C (c 0) + Polynomial.C (a - b) * Polynomial.X +
    Polynomial.C b * Polynomial.X ^ 2
  refine ⟨p, ?_, ?_⟩
  · dsimp only [p]
    compute_degree
  · intro n
    change p.eval (n : ℝ) = c n
    have h := NormalQuadraticWaist.actual_first_coefficient_interpolation G H A B W D n f
    change c n = c 0 + (n : ℝ) * (c 1 - c 0) +
      (Nat.choose n 2 : ℝ) * (c 2 - 2 * c 1 + c 0) at h
    rw [h, Nat.cast_choose_two]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, a, b]
    ring

end WP.V5.Spectral.Classical
