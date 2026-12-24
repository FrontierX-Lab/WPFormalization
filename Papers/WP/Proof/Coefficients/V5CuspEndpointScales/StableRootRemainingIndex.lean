import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableConvolutionWindow

/-! The actual Euler relation centers the remaining integer degree at
the distinguished stable vertex. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspEndpoint
open scoped BigOperators

/-- Every choice in the fixed complementary bands leaves a valid
near-center cusp degree for the largest stable factor. The summed
complexity defect and the original inherited cusp shift are retained. -/
theorem remaining_degree_in_root_window {w : ℕ} (root : Fin w)
    (H σ : Fin w → ℝ) (Ψ D L A : ℝ)
    (n a : ℕ) (ha : a ≤ n) (d : Fin w → ℕ)
    (hTotal : (∑ i,H i) = A-D) (hMother : A*Ψ = (n:ℝ)-1)
    (hσ : 1 ≤ σ root) (hΨ : 0 ≤ Ψ) (hΨσ : Ψ ≤ 4*σ root)
    (hL : 0 ≤ L) (hLargest : ∀ i, σ i ≤ σ root)
    (hComplement : ∀ i ≠ root, |(d i:ℝ)-H i*Ψ| ≤ L*σ i)
    (hRoot : (|(1:ℝ)-a|+4*|D|+(w:ℝ)*L)*σ root ≤ H root*Ψ) :
    let m := ∑ i ∈ Finset.univ.erase root,d i
    m ≤ n-a ∧
      |(((n-a-m:ℕ):ℝ)-H root*Ψ)/σ root| ≤ |(1:ℝ)-a|+4*|D|+(w:ℝ)*L := by
  classical
  intro m
  let S := Finset.univ.erase root
  let E := ∑ i ∈ S,((d i:ℝ)-H i*Ψ)
  let C := |(1:ℝ)-a|+4*|D|+(w:ℝ)*L
  have hs : 0 < σ root := zero_lt_one.trans_le hσ
  have hSum : (∑ i ∈ S,H i*Ψ)+H root*Ψ = (n:ℝ)-1-D*Ψ := by
    rw [←Finset.sum_mul,←add_mul]
    have he : (∑ i ∈ S,H i)+H root = ∑ i,H i :=
      Finset.sum_erase_add _ _ (Finset.mem_univ root)
    rw [he,hTotal,sub_mul,hMother]
  have hDelta : ((n-a:ℕ):ℝ)-(m:ℝ)-H root*Ψ = 1-(a:ℝ)+D*Ψ-E := by
    rw [Nat.cast_sub ha]
    dsimp only [m,E]
    rw [Nat.cast_sum,Finset.sum_sub_distrib]
    linarith only [hSum]
  have hBandSum : |E| ≤ ((w:ℝ)*L)*σ root := by
    calc
      _ ≤ ∑ i ∈ S, |(d i:ℝ)-H i*Ψ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ S, L*σ root := by
        apply Finset.sum_le_sum
        intro i hi
        have hne : i ≠ root := (Finset.mem_erase.mp hi).1
        exact (hComplement i hne).trans (mul_le_mul_of_nonneg_left (hLargest i) hL)
      _ = (S.card:ℝ)*(L*σ root) := by simp
      _ ≤ (w:ℝ)*(L*σ root) := by
        have hc : S.card ≤ w := by
          simpa only [S,Finset.card_univ,Fintype.card_fin] using
            Finset.card_le_card (Finset.erase_subset root Finset.univ)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hL hs.le)
      _ = _ := by ring
  have hDef : |D*Ψ| ≤ (4*|D|)*σ root := by
    rw [abs_mul,abs_of_nonneg hΨ]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hΨσ (abs_nonneg D)
  have hShift : |(1:ℝ)-a| ≤ |(1:ℝ)-a| * σ root :=
    le_mul_of_one_le_right (abs_nonneg _) hσ
  have hAbs : |((n-a:ℕ):ℝ)-(m:ℝ)-H root*Ψ| ≤ C*σ root := by
    rw [hDelta,sub_eq_add_neg (1-(a:ℝ)+D*Ψ) E]
    calc
      _ ≤ |1-(a:ℝ)+D*Ψ|+|-E| := abs_add_le _ _
      _ ≤ (|(1:ℝ)-a|+|D*Ψ|)+|E| := by
        rw [abs_neg]
        exact add_le_add (abs_add_le (1-(a:ℝ)) (D*Ψ)) le_rfl
      _ ≤ _ := by unfold C; nlinarith only [hBandSum,hDef,hShift]
  have hm : m ≤ n-a := by
    have hr := (abs_le.mp hAbs).1
    have hn : (m:ℝ) ≤ ((n-a:ℕ):ℝ) := by linarith [hRoot]
    exact_mod_cast hn
  refine ⟨hm,?_⟩
  rw [Nat.cast_sub hm,abs_div,abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr hAbs

end WP.V5.Stage1.CuspEndpoint
