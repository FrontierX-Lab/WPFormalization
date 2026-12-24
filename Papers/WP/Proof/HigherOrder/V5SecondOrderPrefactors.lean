import Papers.WP.Proof.Marked.PrefactorThirdOrder
import Papers.WP.Proof.HigherOrder.FirstOrder

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma second_order_prefactors_proved (P : PsiTheory) :
    (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |W P (g-1) (p+2) Y/W P g p Y-(1-alpha p Y/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^2) ∧
    (∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |W P g (p-1) Y/W P g p Y-
        A Y/(complexity g p:ℝ)*(1+(1-transportBeta (p-1) Y)/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^3) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ Y ∈ Icc (0:ℝ) y₀,
      |2*W P (g-1) (p+1) Y/W P g p Y-
        2*A Y/(complexity g p:ℝ)*
          (1+(1-transportBeta (p+1) Y-alpha p Y)/(complexity g p:ℝ))| ≤
        C/(complexity g p:ℝ)^3) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    obtain ⟨C,hC,G,he⟩ := WP.marked_genus_second_order_all P p
    exact ⟨C,hC,max G 2,by omega,fun g hg => he g ((le_max_left _ _).trans hg)⟩
  · intro p hp
    obtain ⟨C,hC,G,he⟩ := WP.W_merge_prefactor_third_order P p (by omega)
    refine ⟨C,hC,max G 2,by omega,?_⟩
    intro g hg Y hY
    simpa only [transportBeta,dilatonBeta] using he g ((le_max_left _ _).trans hg) Y hY
  · intro p hp
    obtain ⟨C,hC,G,he⟩ := WP.W_nonseparating_prefactor_third_order P p hp
    refine ⟨C,hC,max G 2,by omega,?_⟩
    intro g hg Y hY
    simpa only [transportBeta,dilatonBeta,mul_div_assoc] using he g ((le_max_left _ _).trans hg) Y hY

end WP.HigherOrder.V5
