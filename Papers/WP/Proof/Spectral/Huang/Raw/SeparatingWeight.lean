import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingBookkeeping
import Papers.WP.Proof.Spectral.Huang.Raw.IndexedProductVolume
import Papers.WP.Proof.Spectral.Huang.Raw.CarrierWeight

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

lemma append_zero_vector (a : ℕ) :
    Fin.append (fun _ : Fin a => (0:ℝ)) (fun _ : Fin 1 => 0) = fun _ => 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

lemma separatingWeight_zero {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {g n : ℕ} (q : SeparatingAllocation g n) :
    separatingWeight G q 0 = (Nat.choose n q.val.2:ℝ)*
      (cuspVolume G q.val.1 (q.val.2+1)*
        cuspVolume G (g-q.val.1) (n-q.val.2+1))/cuspVolume G g n := by
  unfold separatingWeight
  rw [append_zero_vector,append_zero_vector]
  rfl

/-- The actual ordered separating weight from two stable components. -/
theorem separating_gamma_weight_bound (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n : ℕ, ∀ q : SeparatingAllocation g n,
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      separatingWeight G q 0 ≤ Θ*B^3*(Nat.choose n q.val.2:ℝ)*
        (Real.Gamma (leftComplexity q:ℝ)*Real.Gamma (rightComplexity q:ℝ))/
          Real.Gamma (complexity g n) := by
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := actual_product_gamma_ratio_indexed P G
  refine ⟨B,κ,hB,hκ,g₀,hg₀,?_⟩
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

end WP.V5.Spectral.RawFollowup
