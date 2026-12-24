import Papers.WP.Proof.Spectral.Huang.SeparatingFirst.FirstSeparatingProfiles

noncomputable section
universe u v
namespace WP.V5.Spectral.SeparatingFirstProof
open WP WP.External WP.V5.Spectral.RetainedProof

/-- ENTIRE original ordered separating j1 coefficient, every n>=0,R>=1,
physical x>=0, same G and original4pi^2. -/
theorem separating_first_coefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R:ℕ)(hR:1 ≤ R)(x:ℝ)(hx:0 ≤ x) :
    separatingKernelCoefficient G n R 1 x=
      (wpVolume G 1 1 (carrierBoundaryLengths 0 (fun _:Fin 1=>x))+
        (Nat.choose n 2:ℝ))*boundaryFactor 0 x/(4*Real.pi^2) := by
  rw [separating_first_two_types G n R hR x,
    first_handle_endpoint_profile G n R hR x hx,first_pants_endpoint_profile G n R hR x hx]
  ring

/-- Literal quadratic selector. The genus1 physical volume cancels and the
two ordered placements retain exactly Phi/(4pi^2). -/
theorem separating_first_second_difference {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (R:ℕ)(hR:1 ≤ R)(x:ℝ)(hx:0 ≤ x) :
    separatingKernelCoefficient G 2 R 1 x-2*separatingKernelCoefficient G 1 R 1 x+
      separatingKernelCoefficient G 0 R 1 x=boundaryFactor 0 x/(4*Real.pi^2) := by
  rw [separating_first_coefficient G 2 R hR x hx,
    separating_first_coefficient G 1 R hR x hx,separating_first_coefficient G 0 R hR x hx]
  norm_num only [Nat.choose_self,Nat.choose_eq_zero_of_lt (by decide:1<2),
    Nat.choose_eq_zero_of_lt (by decide:0<2),Nat.cast_one,Nat.cast_zero]
  ring

end WP.V5.Spectral.SeparatingFirstProof
