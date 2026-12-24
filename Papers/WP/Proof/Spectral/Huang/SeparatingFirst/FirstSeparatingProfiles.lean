import Papers.WP.Proof.Spectral.Huang.SeparatingFirst.FirstSeparatingFiniteSum
import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.GeneralLeadingCoefficient
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativePantsVolume

noncomputable section
universe u v
namespace WP.V5.Spectral.SeparatingFirstProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.GeneralLeadingVolumeProof WP.V5.Spectral.NativeQuadraticWaistProof
  Finset

lemma zero_and_one_boundary_nonnegative (a:ℕ)(x:ℝ)(hx:0 ≤ x) :
    ∀i,0 ≤ carrierBoundaryLengths a (fun _:Fin 1=>x) i := by
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa only [carrierBoundaryLengths,Fin.append_left] using (le_refl (0:ℝ))
  · simpa only [carrierBoundaryLengths,Fin.append_right] using hx

/-- Exact small genus1 first term. Its actual V1,1 is retained; the proof
does not guess its intersection-number normalization. -/
lemma first_handle_endpoint_profile {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R:ℕ)(hR:1 ≤ R)(x:ℝ)(hx:0 ≤ x) :
    firstSmallEndpointTerm G n (firstHandleEndpoint R hR) x=
      wpVolume G 1 1 (carrierBoundaryLengths 0 (fun _:Fin 1=>x))*
        boundaryFactor 0 x/(8*Real.pi^2) := by
  unfold firstSmallEndpointTerm firstHandleEndpoint
  norm_num only [ite_true,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_one]
  rw [general_delta_one_leading_coefficient G n 1 n 1 (by omega) (by omega)
    (fun _:Fin 1=>x) (fun _=>hx),Fin.prod_univ_one]
  ring

/-- Exact small two-cusp pants first term, including unavailable n=0,1.
V0,3=1 is the existing genuine finite numerical volume proof. -/
lemma first_pants_endpoint_profile {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R:ℕ)(hR:1 ≤ R)(x:ℝ)(hx:0 ≤ x) :
    firstSmallEndpointTerm G n (firstPantsEndpoint R hR) x=
      (Nat.choose n 2:ℝ)*boundaryFactor 0 x/(8*Real.pi^2) := by
  unfold firstSmallEndpointTerm firstPantsEndpoint
  norm_num only [ite_true,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_one]
  by_cases hn:2 ≤ n
  · rw [actual_pants_volume G (carrierBoundaryLengths 2 (fun _:Fin 1=>x))
      (zero_and_one_boundary_nonnegative 2 x hx),
      general_delta_one_leading_coefficient G n 0 (n-2) 1 (by omega) (by omega)
        (fun _:Fin 1=>x) (fun _=>hx),Fin.prod_univ_one]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega:n<2),Nat.cast_zero]
    ring

end WP.V5.Spectral.SeparatingFirstProof
