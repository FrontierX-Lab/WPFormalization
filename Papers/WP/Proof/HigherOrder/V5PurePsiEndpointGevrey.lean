import Papers.WP.Proof.HigherOrder.V5PureXiGevreyMatching
import Papers.WP.Proof.HigherOrder.V5EndpointGenusScaling
import Papers.WP.Proof.HigherOrder.V5EndpointLeadingNormalization

noncomputable section
namespace WP.HigherOrder.V5
open Filter PowerSeries

def actualPurePsiEndpointSeries : Series :=
  actualZeroInstantonGSeries*finiteExp actualPureXiLogSeries

lemma purePsiEndpoint_gevrey_sequence (P : PsiTheory) :
    Analysis.GevreyOneSequence (fun g : ℕ => (g:ℝ))
      (fun g => Real.pi*pureC P g (List.replicate (3*g-3) 2)) actualPurePsiEndpointSeries := by
  have he := Analysis.GevreyOneSequence.mul _ _ _ tendsto_natCast_atTop_atTop _ _
    zero_instanton_genus_gevrey_sequence actualPureXi_gevrey_sequence
  change Analysis.GevreyOneSequence _ _ actualPurePsiEndpointSeries at he
  apply Analysis.GevreyOneSequence.congr _ _ _ _ he
  filter_upwards [eventually_ge_atTop 2] with g hg
  exact ((endpoint_leading_normalization_proved P).1 g hg).2.symm

lemma purePsiEndpoint_all_orders (P : PsiTheory) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ g K : ℕ, 2 ≤ g →
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-
        Analysis.inversePowerTruncation actualPurePsiEndpointSeries K g| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) := by
  obtain ⟨C,B,hC,hB,herr⟩ := Analysis.GevreyOneSequence.all_orders _ _
    tendsto_natCast_atTop_atTop _ (purePsiEndpoint_gevrey_sequence P)
  exact ⟨C,B,hC,hB,fun g K hg => herr g (by exact_mod_cast (show 0<g by omega)) K⟩

end WP.HigherOrder.V5
