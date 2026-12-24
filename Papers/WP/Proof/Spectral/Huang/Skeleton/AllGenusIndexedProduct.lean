import Papers.WP.Proof.Spectral.Huang.Skeleton.AllGenusProductVolume

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.AllGenusWeightProof
open WP WP.External Finset

theorem actual_product_gamma_ratio_indexed (P : PsiTheory)
    (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      ∀ a b : ι → ℕ, (∀i, Stable (a i) (b i)) →
      (∑i, complexity (a i) (b i)) = complexity g n →
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      (∏i, cuspVolume G (a i) (b i))/cuspVolume G g n ≤
        Θ*B^(Fintype.card ι+1)*(∏i,Real.Gamma (complexity (a i) (b i)))/
          Real.Gamma (complexity g n) := by
  obtain ⟨B,κ,hB,hκ,h⟩ := actual_product_gamma_ratio_exponential P G
  refine ⟨B,κ,hB,hκ,?_⟩
  intro g hg n ι _ _ a b hs hsum Θ hΘ hΘinv
  let e := (Fintype.equivFin ι).symm
  have hsum' : (∑i : Fin (Fintype.card ι), complexity (a (e i)) (b (e i))) =
      complexity g n := (Equiv.sum_comp e _).trans hsum
  have hh := h g hg n (Fintype.card ι) (Fintype.card_pos_iff.mpr inferInstance)
    (fun i => a (e i)) (fun i => b (e i)) (fun i => hs (e i)) hsum' Θ hΘ hΘinv
  have hv := Equiv.prod_comp e (fun i => cuspVolume G (a i) (b i))
  have hΓ := Equiv.prod_comp e (fun i => Real.Gamma (complexity (a i) (b i):ℝ))
  rw [hv,hΓ] at hh
  exact hh

end WP.V5.Spectral.AllGenusWeightProof
