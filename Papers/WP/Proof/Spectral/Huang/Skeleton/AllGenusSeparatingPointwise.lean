import Papers.WP.Proof.Spectral.Huang.Skeleton.AllGenusIndexedProduct
import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingPointwise
import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingRecordCount
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralSeparatingProof
open WP WP.External Finset RawFollowup
/-- The actual ordered separating weight from two stable components. -/
theorem separating_gamma_weight_bound (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, ∀ q : SeparatingAllocation g n,
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      separatingWeight G q 0 ≤ Θ*B^3*(Nat.choose n q.val.2:ℝ)*
        (Real.Gamma (leftComplexity q:ℝ)*Real.Gamma (rightComplexity q:ℝ))/
          Real.Gamma (complexity g n) := by
  obtain ⟨B,κ,hB,hκ,h⟩ := AllGenusWeightProof.actual_product_gamma_ratio_indexed P G
  refine ⟨B,κ,hB,hκ,?_⟩
  intro g hg n q Θ hΘ hΘinv
  let a : Fin 2 → ℕ := ![q.val.1,g-q.val.1]
  let b : Fin 2 → ℕ := ![q.val.2+1,n-q.val.2+1]
  have hs (i : Fin 2) : Stable (a i) (b i) := by
    fin_cases i
    · exact left_stable q
    · exact right_stable q
  have hsum : (∑i:Fin 2,complexity (a i) (b i))=complexity g n := by
    simpa only [Fin.sum_univ_two,a,b,Matrix.cons_val_zero,Matrix.cons_val_one,
      leftComplexity,rightComplexity] using separating_complexity_budget q
  have hh := h g hg n (Fin 2) a b hs hsum Θ hΘ hΘinv
  simp only [Fin.prod_univ_two,Fintype.card_fin,a,b,Matrix.cons_val_zero,Matrix.cons_val_one,
    ] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Nat.choose n q.val.2) (α:=ℝ))
  rw [separatingWeight_zero G q]
  dsimp only [leftComplexity,rightComplexity]
  convert hmul using 1 <;> norm_num <;> ring

theorem separating_weight_binomial (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 1 ≤ B ∧ 0 < κ ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, ∀ q : SeparatingAllocation g n,
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      separatingWeight G q 0 ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
        (separatingDeficit q:ℝ)/(Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) := by
  obtain ⟨B,κ,hB,hκ,h⟩ := separating_gamma_weight_bound P G
  refine ⟨B^3,κ,one_le_pow₀ (by linarith),hκ,?_⟩
  intro g hg n q Θ hΘ hΘinv
  have hh := h g hg n q Θ hΘ hΘinv
  have hγ := separating_gamma_binomial q hg
  calc
    _ ≤ _ := hh
    _ = (B^3*Θ*(Nat.choose n q.val.2:ℝ))*
        ((Real.Gamma (leftComplexity q:ℝ)*Real.Gamma (rightComplexity q:ℝ))/
          Real.Gamma (complexity g n)) := by ring
    _ = _ := by rw [hγ]; ring


end WP.V5.Spectral.LiteralSeparatingProof
