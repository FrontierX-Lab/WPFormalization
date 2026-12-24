import Papers.WP.Proof.Spectral.Huang.Mean.CorrectionObjects
import Papers.WP.Proof.Spectral.Huang.Classical.OriginalCuspPolynomialityClassical
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Cast

/-! Independent published input, not v5's growing-cusp mean theorem.
Huang arXiv:2611.01477v1 Proposition3.8, equations3.55--3.59, printedpp24--26.
The COMPLETE statement and proof were read: three literal simple kernels and
five surviving carrier configurations, both orientations/repetitions and the
intrinsic orbifold convention; n=0,1 are expressly included. This is only its
quadratic polynomiality consequence for the source-canonical original family.
The independently proved asymptotic uniqueness identifies that source family
with any chosen original4.8 expansion, including originalCoefficients here.
No critical threshold, eta/model identity, count, or growing-cusp limit occurs.
-/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External CriticalCountProof

/-- Only the independent original first-correction computation. Its numerical
normalization will be recovered by actual second differences below. -/
theorem original_first_correction_quadratic {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (f : HuangTestSpace) :
    ∃ x y z : ℝ, ∀ n : ℕ,
      originalCoefficients G H A 1 n f = x + (n : ℝ) * y + (Nat.choose n 2 : ℝ) * z := by
  obtain ⟨p, hp, hvalues⟩ := ZeroCuspTransfer.original_cusp_polynomiality G H A 1 (by omega) f
  refine ⟨p.coeff 0, p.coeff 1+p.coeff 2, 2*p.coeff 2, ?_⟩
  intro n
  rw [← hvalues n, p.eval_eq_sum_range' (n := 3) (by omega) (n : ℝ), Nat.cast_choose_two]
  norm_num [Finset.sum_range_succ]
  ring

end WP.V5.Spectral.CriticalMeanProof
