import Papers.WP.Proof.Spectral.Huang.SeparatingFirst.FirstSeparatingEndpoints
import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.FirstOrderKernelBinomial

noncomputable section
universe u v
namespace WP.V5.Spectral.SeparatingFirstProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.GeneralLeadingVolumeProof Finset

/-- The literal small-endpoint summand, extended to unavailable cusp labels
ONLY by the original choose(n,a)=0 factor. No measure or coefficient is chosen. -/
def firstSmallEndpointTerm {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n:ℕ){R:ℕ}(e:SmallSeparatingEndpoint R)(x:ℝ) : ℝ :=
  (Nat.choose n e.val.2:ℝ)*wpVolume G e.val.1 (e.val.2+1)
    (carrierBoundaryLengths e.val.2 (fun _:Fin 1=>x))*
    (if 2*(e.val.1:ℕ)+(e.val.2:ℕ)-1 ≤ 1 then
      ((8*Real.pi^2)^(2*(e.val.1:ℕ)+(e.val.2:ℕ)-1))⁻¹*
        localShiftedCoefficient G n e.val.1 (2*(e.val.1:ℕ)+(e.val.2:ℕ)-1)
          (n-e.val.2) 1 (fun _=>x) (1-(2*(e.val.1:ℕ)+(e.val.2:ℕ)-1)) else 0)

lemma first_small_endpoint_unavailable_zero {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n:ℕ){R:ℕ}(e:SmallSeparatingEndpoint R)(hn:¬(e.val.2:ℕ) ≤ n)(x:ℝ) :
    firstSmallEndpointTerm G n e x=0 := by
  have hc:Nat.choose n (e.val.2:ℕ)=0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold firstSmallEndpointTerm
  rw [hc,Nat.cast_zero]
  ring

/-- Both ORIGINAL ordered placements are counted; the factor2 is derived
from the literal Fin2 product, not inserted as an orientation convention. -/
lemma separating_first_full_small_sum {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R:ℕ)(x:ℝ) :
    separatingKernelCoefficient G n R 1 x=
      2*∑e:SmallSeparatingEndpoint R,firstSmallEndpointTerm G n e x := by
  classical
  unfold separatingKernelCoefficient
  change (∑e:AvailableRetainedEndpoint R n,firstSmallEndpointTerm G n e.val.2 x)=_
  calc
    _ = ∑e:OrderedRetainedEndpoint R,firstSmallEndpointTerm G n e.2 x := by
      have ht := subtype_sum_of_zero_outside
        (fun e:OrderedRetainedEndpoint R=>(e.2.val.2:ℕ) ≤ n)
        (fun e=>firstSmallEndpointTerm G n e.2 x)
        (fun e he=>first_small_endpoint_unavailable_zero G n e.2 he x)
      convert ht using 1
      congr 1
      ext e
      simp only [mem_univ]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      ring

/-- Exact restriction to the two actual stable first-order endpoint types.
All higher deficits are killed by the original coefficient indicator. -/
lemma separating_first_two_types {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R:ℕ)(hR:1 ≤ R)(x:ℝ) :
    separatingKernelCoefficient G n R 1 x=
      2*(firstSmallEndpointTerm G n (firstHandleEndpoint R hR) x+
        firstSmallEndpointTerm G n (firstPantsEndpoint R hR) x) := by
  classical
  rw [separating_first_full_small_sum]
  congr 1
  calc
    _ = ∑e∈{firstHandleEndpoint R hR,firstPantsEndpoint R hR},firstSmallEndpointTerm G n e x := by
      symm
      apply sum_subset (subset_univ _)
      intro e _he hnot
      by_cases hd:2*(e.val.1:ℕ)+(e.val.2:ℕ)-1 ≤ 1
      · rcases first_endpoint_cases hR e hd with he|he
        · exact False.elim (hnot (mem_insert.mpr (Or.inl he)))
        · exact False.elim (hnot (mem_insert.mpr (Or.inr (mem_singleton.mpr he))))
      · unfold firstSmallEndpointTerm
        rw [ite_eq_right hd,mul_zero]
    _ = _ := by rw [sum_pair (first_endpoints_ne R hR)]

end WP.V5.Spectral.SeparatingFirstProof
