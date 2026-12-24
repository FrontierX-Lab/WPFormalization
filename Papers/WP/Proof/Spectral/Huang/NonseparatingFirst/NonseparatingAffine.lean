import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.NonseparatingFirstCoefficient

noncomputable section
universe u v
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP WP.External WP.V5.Spectral.RetainedProof

/-- Exact affine cusp dependence, proved from the independently identified
native first coefficient rather than inferred from a coarse growth estimate. -/
theorem nonseparating_first_affine {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(n:ℕ)(x:ℝ)(hx:0 ≤ x) :
    nonseparatingVolumeCoefficient G n 1 x=
      nonseparatingVolumeCoefficient G 0 1 x-
        (n:ℝ)*(firstBoundaryProfile x*(Real.cosh (x/2)+1)/Real.pi^2) := by
  rw [nonseparating_first_coefficient G n x hx,nonseparating_first_coefficient G 0 x hx]
  push_cast
  ring

/-- Source's removable zero boundary value, with n=0,1 included. -/
theorem nonseparating_first_at_zero {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(n:ℕ) :
    nonseparatingVolumeCoefficient G n 1 0=(3-2*(n:ℝ))/Real.pi^2 := by
  exact (nonseparating_zero_and_first_coefficients G n 0 (le_refl 0)).2.trans
    (first_nonseparating_value_zero n)

/-- Literal vanishing second finite difference of the original coefficient. -/
theorem nonseparating_first_second_difference {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(n:ℕ)(x:ℝ)(hx:0 ≤ x) :
    nonseparatingVolumeCoefficient G (n+2) 1 x-
      2*nonseparatingVolumeCoefficient G (n+1) 1 x+
        nonseparatingVolumeCoefficient G n 1 x=0 := by
  rw [nonseparating_first_coefficient G (n+2) x hx,
    nonseparating_first_coefficient G (n+1) x hx,
    nonseparating_first_coefficient G n x hx]
  push_cast
  ring

end WP.V5.Spectral.NonseparatingFirstProof
