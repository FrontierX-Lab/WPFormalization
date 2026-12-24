import Papers.WP.Proof.HigherOrder.V5EndpointUnmarkedGevrey
import Papers.WP.Proof.HigherOrder.V5FallingGammaEndpointWindow

noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

theorem endpoint_gevrey_proved (P : PsiTheory) :
    ∃ c₀ C B : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < B ∧
      (∀ g K : ℕ, 2 ≤ g → (K:ℝ) ≤ c₀*(g:ℝ) →
        |External.normalizedZeroInstanton g-
          ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ)*
            Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ))/Real.Gamma (2*(g:ℝ)-1/2)| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
        |External.normalizedZeroInstanton g-Analysis.inversePowerTruncation actualZeroInstantonGSeries K g| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
        |External.normalizedZeroInstanton g-Analysis.inversePowerTruncation endpointZ K (2*(g:ℝ)-2)| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
        |Real.pi*pureC P g (List.replicate (3*g-3) 2)-
          Analysis.inversePowerTruncation actualPurePsiEndpointSeries K g| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1)) ∧
      (∀ p : ℕ, ∃ Cₚ Bₚ : ℝ, 0 < Cₚ ∧ 0 < Bₚ ∧
        ∀ g K : ℕ, 2 ≤ g → (K:ℝ) ≤ c₀*(g:ℝ) →
          |External.normalizedZeroInstanton g-
            Analysis.inversePowerTruncation (complexityShift p endpointZ) K (complexity g p)| ≤
              Cₚ*Bₚ^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) ∧
          |Real.log (exactEndpoint P g p)-
              Analysis.inversePowerTruncation (finiteLog (endpointSeries p)) K (complexity g p)| +
          |exactEndpoint P g p-Analysis.inversePowerTruncation (endpointSeries p) K (complexity g p)| ≤
              Cₚ*Bₚ^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) := by
  obtain ⟨Cf,Bf,hCf,hBf,hfall⟩ := falling_gamma_endpoint_common_window
  obtain ⟨Cu,Bu,hCu,hBu,hunmarked⟩ := endpoint_unmarked_all_orders P
  let C : ℝ := Cf+Cu
  let B : ℝ := Bf+Bu
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hCfC : Cf ≤ C := by dsimp [C]; linarith
  have hCuC : Cu ≤ C := by dsimp [C]; linarith
  have hBfB : Bf ≤ B := by dsimp [B]; linarith
  have hBuB : Bu ≤ B := by dsimp [B]; linarith
  refine ⟨1/16,C,B,by norm_num,hC,hB,?_,?_⟩
  · intro g K hg hK
    obtain ⟨hz,hh,hp⟩ := hunmarked g K hg
    refine ⟨?_,?_,?_,?_⟩
    · apply (hfall g K hg hK).trans
      gcongr
    · apply hz.trans
      gcongr
    · apply hh.trans
      gcongr
    · apply hp.trans
      gcongr
  · exact endpoint_fixed_marking_common_window P (1/16)

theorem fixed_order_endpoint_proved (P : PsiTheory) :
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-
        Analysis.inversePowerTruncation actualPurePsiEndpointSeries K g| ≤ C/(g:ℝ)^(K+1)) ∧
    (∀ p K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.log (exactEndpoint P g p)-
          Analysis.inversePowerTruncation (finiteLog (endpointSeries p)) K (complexity g p)| +
      |exactEndpoint P g p-Analysis.inversePowerTruncation (endpointSeries p) K (complexity g p)| ≤
        C/(complexity g p : ℝ)^(K+1)) := by
  obtain ⟨C,B,hC,hB,herr⟩ := purePsiEndpoint_all_orders P
  constructor
  · intro K
    refine ⟨C*B^(K+1)*((K+1).factorial:ℝ),by positivity,2,by omega,?_⟩
    intro g hg
    exact herr g K hg
  · intro p K
    obtain ⟨Cp,Bp,hCp,hBp,hmarked⟩ := endpoint_fixed_marking_all_orders P p
    refine ⟨Cp*Bp^(K+1)*((K+1).factorial:ℝ),by positivity,2,by omega,?_⟩
    intro g hg
    exact (hmarked g K hg).2

end WP.HigherOrder.V5
