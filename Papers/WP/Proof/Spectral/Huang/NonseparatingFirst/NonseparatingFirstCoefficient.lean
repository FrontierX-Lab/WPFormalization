import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.NonseparatingFirstLimitDictionary
import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.FirstInverseLimits

noncomputable section
universe u v
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP WP.External WP.V5.Spectral.RetainedProof Filter
open scoped Topology

/-- Leading and first coefficients of the ORIGINAL literal inverseLimit
sequence at g=i+3, not a chosen expansion family. All n>=0 are retained. -/
theorem nonseparating_zero_and_first_coefficients {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(n:ℕ)(x:ℝ)(hx:0 ≤ x) :
    nonseparatingVolumeCoefficient G n 0 x=simpleLeadingKernel x ∧
    nonseparatingVolumeCoefficient G n 1 x=firstNonseparatingValue n x := by
  have hs:Tendsto (fun i:ℕ=>((i+3:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hf := (actual_nonseparating_first_residual_limit G n x hx).comp
    (tendsto_add_atTop_nat 3)
  have h := inverse_limits_zero_one_of_first_residual
    (fun i=>huangNonseparatingKernel G (i+3) n x)
    (fun i=>((i+3:ℕ):ℝ)) (firstBoundaryProfile x^2) (firstNonseparatingValue n x) hs hf
  change _ = _ ∧ _ = _
  exact ⟨h.1.trans (first_profile_squared x),h.2⟩

/-- Exact Huang3.47 on the SAME actual geometric inverse-limit coefficient. -/
theorem nonseparating_first_coefficient {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(n:ℕ)(x:ℝ)(hx:0 ≤ x) :
    nonseparatingVolumeCoefficient G n 1 x=
      ((2-(n:ℝ))*firstBoundaryProfile x*(Real.cosh (x/2)+1)-
        Real.cosh (x/2)^2)/Real.pi^2 :=
  (nonseparating_zero_and_first_coefficients G n x hx).2

end WP.V5.Spectral.NonseparatingFirstProof
