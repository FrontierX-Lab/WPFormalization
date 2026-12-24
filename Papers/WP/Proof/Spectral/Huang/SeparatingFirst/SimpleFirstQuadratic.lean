import Papers.WP.Proof.Spectral.Huang.SeparatingFirst.FirstSeparatingCoefficient
import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.NonseparatingAffine
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleKernelPointwise

noncomputable section
universe u v
namespace WP.V5.Spectral.SeparatingFirstProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.NonseparatingFirstProof

/-- Exact same-native simple kernel quadratic selector. It is a coefficient
identity, with no expectation, limit, detector or F_s hypothesis. -/
theorem simple_first_second_difference {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (R:ℕ)(hR:1 ≤ R)(x:ℝ)(hx:0 ≤ x) :
    simpleVolumeCoefficient G 2 R 1 x-2*simpleVolumeCoefficient G 1 R 1 x+
      simpleVolumeCoefficient G 0 R 1 x=boundaryFactor 0 x/(4*Real.pi^2) := by
  have hu := nonseparating_first_second_difference G 0 x hx
  norm_num only [Nat.zero_add] at hu
  have hs := separating_first_second_difference G R hR x hx
  unfold simpleVolumeCoefficient
  linarith

/-- Exact cusp polynomial with native n=0,1 base coefficients. No arbitrary
Lambda family is used; all n>=0 and the physical zero endpoint are retained. -/
theorem simple_first_quadratic {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R:ℕ)(hR:1 ≤ R)(x:ℝ)(hx:0 ≤ x) :
    simpleVolumeCoefficient G n R 1 x=
      simpleVolumeCoefficient G 0 R 1 x+(n:ℝ)*
        (simpleVolumeCoefficient G 1 R 1 x-simpleVolumeCoefficient G 0 R 1 x)+
      (Nat.choose n 2:ℝ)*boundaryFactor 0 x/(4*Real.pi^2) := by
  unfold simpleVolumeCoefficient
  rw [nonseparating_first_affine G n x hx,nonseparating_first_affine G 1 x hx,
    separating_first_coefficient G n R hR x hx,
    separating_first_coefficient G 1 R hR x hx,separating_first_coefficient G 0 R hR x hx]
  norm_num only [Nat.choose_self,Nat.choose_eq_zero_of_lt (by decide:1<2),
    Nat.choose_eq_zero_of_lt (by decide:0<2),Nat.cast_one,Nat.cast_zero]
  ring

end WP.V5.Spectral.SeparatingFirstProof
