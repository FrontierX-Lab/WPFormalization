import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Quadratic
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.Uniqueness

/-! The canonical weighted cusp polynomial acts on every smooth test at
the original multiplier interval, including tests flat at the spectral edge. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped Topology Distributions
universe u v w

namespace WP.V5.Spectral.ActualMeanCorrection

open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
  (E : ActualWeightedExtension G H A b)

set_option maxHeartbeats 0 in
-- The same polynomial approximation is passed through three coupled limits.
include B W D in
/-- The polynomial identity for the same orbital coefficient passes to
all smooth germs by finite-order approximation. -/
theorem actual_cusp_quadratic_smooth (ξ : ℝ → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (n : ℕ) (hn : 1 ≤ n) :
    E.functional n ξ =
      (3*E.functional 1 ξ-3*E.functional 2 ξ+E.functional 3 ξ) +
      (n:ℝ)*(3*E.functional 2 ξ-2*E.functional 1 ξ-E.functional 3 ξ) +
      (Nat.choose n 2:ℝ)*(E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ) := by
  let p (Q : ℕ) := shiftedChebyshevTruncation (huangMultiplierA b) ξ Q
  let K (k Q : ℕ) := E.functional k (fun x => (p Q).eval x)
  have h (k : ℕ) (hk : 1≤k) : Tendsto (K k) atTop (𝓝 (E.functional k ξ)) :=
    ActualRadon.actual_extension_polynomial_tendsto E k hk ξ hξ
  have h₁ := h 1 le_rfl
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have hconst := ((h₁.const_mul 3).sub (h₂.const_mul 3)).add h₃
  have hlin := (((h₂.const_mul 3).sub (h₁.const_mul 2)).sub h₃).const_mul (n:ℝ)
  have hquad := (((h₃.sub (h₂.const_mul 2)).add h₁).const_mul (Nat.choose n 2:ℝ))
  have hPoly (Q : ℕ) : K n Q =
      (3*K 1 Q-3*K 2 Q+K 3 Q)+(n:ℝ)*(3*K 2 Q-2*K 1 Q-K 3 Q)+
        (Nat.choose n 2:ℝ)*(K 3 Q-2*K 2 Q+K 1 Q) := by
    obtain ⟨L,T,_,_,_,hTest⟩ := actual_bump_tests b
    let f := polynomialTestInSpace b L T hTest (Polynomial.X*p Q)
    have hg := actual_source_first_correction_quadratic G H A B W D n f
    simp only [correctionW0,correctionW1,correctionW2,f,polynomialTestInSpace_coe] at hg
    simpa only [K,firstCorrection,E.polynomial n hn,E.polynomial 1 le_rfl,
      E.polynomial 2 (by decide),E.polynomial 3 (by decide)] using hg
  exact tendsto_nhds_unique ((h n hn).congr hPoly) ((hconst.add hlin).add hquad)

end WP.V5.Spectral.ActualMeanCorrection
