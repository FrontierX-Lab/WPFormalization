import Papers.WP.Proof.Intersection.V5Foundations.ActualPositiveRecursionDefinitions
import Papers.WP.Proof.Intersection.CriticalHomogeneity
/-! Dependence of the literal positive recursion on strictly lower stable
complexities. Unstable separating children vanish before any induction use. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsRecursionProof
open Set
open WP.V5.Task2.Foundations

lemma candidate_rhs_eq_of_lower (Y : ℝ) (U V : ℕ → List ℤ → ℝ)
    (hzeroU : ∀ g ds, (¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) → U g ds = 0)
    (hzeroV : ∀ g ds, (¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) → V g ds = 0)
    (g pivot h : ℕ) (d : List ℕ) (hh : 2 ≤ h)
    (he : complexity g (d.length+1)=h)
    (ih : ∀ g' ds, 1 ≤ ds.length → complexity g' ds.length < h → U g' ds = V g' ds) :
    candidatePositiveRHS U g pivot d Y = candidatePositiveRHS V g pivot d Y := by
  unfold candidatePositiveRHS
  apply congrArg₂ (fun a b : ℝ => a+b)
  · apply congrArg₂ (fun a b : ℝ => a+b)
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      apply congrArg (fun q : ℝ => (2*(d[j]!:ℝ)+1)*q)
      apply Finset.sum_congr rfl
      intro l hl
      apply congrArg (fun q : ℝ => theta Y l*q)
      let c : List ℤ := ((pivot:ℤ)+d[j]!+l-1)::((d.eraseIdx j).map Int.ofNat)
      change U g c = V g c
      apply ih g c (by simp [c])
      dsimp only [c]
      simp only [List.length_cons,List.length_map,List.length_eraseIdx_of_lt hj']
      unfold complexity at *
      omega
    · split_ifs with hg
      · rfl
      · apply congrArg (fun q : ℝ => (1/2:ℝ)*q)
        apply Finset.sum_congr rfl
        intro l hl
        apply congrArg (fun q : ℝ => theta Y l*q)
        apply Finset.sum_congr rfl
        intro u hu
        let c : List ℤ := (u:ℤ)::((pivot:ℤ)+l-2-u)::d.map Int.ofNat
        change U (g-1) c = V (g-1) c
        apply ih (g-1) c (by simp [c])
        dsimp only [c]
        simp only [List.length_cons,List.length_map]
        unfold complexity at *
        omega
  · apply congrArg (fun q : ℝ => (1/2:ℝ)*q)
    apply Finset.sum_congr rfl
    intro l hl
    apply congrArg (fun q : ℝ => theta Y l*q)
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro g₁ hg₁
    apply Finset.sum_congr rfl
    intro I hI
    let c₁ : List ℤ := (u:ℤ)::selected (d.map Int.ofNat) I
    let c₂ : List ℤ := ((pivot:ℤ)+l-2-u)::selected (d.map Int.ofNat) ((Finset.range d.length)\I)
    change U g₁ c₁*U (g-g₁) c₂ = V g₁ c₁*V (g-g₁) c₂
    by_cases hs₁ : Stable g₁ c₁.length
    · by_cases hs₂ : Stable (g-g₁) c₂.length
      · have hgg : g₁ ≤ g := by have := Finset.mem_range.mp hg₁;omega
        have hpart := selected_partition_length (d.map Int.ofNat) I
        simp only [List.length_map] at hpart
        have hc₁ : complexity g₁ c₁.length < h := by
          dsimp only [c₁,c₂] at hs₁ hs₂ ⊢
          simp only [Stable,List.length_cons] at hs₁ hs₂ ⊢
          unfold complexity at *
          omega
        have hc₂ : complexity (g-g₁) c₂.length < h := by
          dsimp only [c₁,c₂] at hs₁ hs₂ ⊢
          simp only [Stable,List.length_cons] at hs₁ hs₂ ⊢
          unfold complexity at *
          omega
        rw [ih g₁ c₁ (by simp [c₁]) hc₁,ih (g-g₁) c₂ (by simp [c₂]) hc₂]
      · rw [hzeroU _ _ (Or.inl hs₂),hzeroV _ _ (Or.inl hs₂),mul_zero,mul_zero]
    · rw [hzeroU _ _ (Or.inl hs₁),hzeroV _ _ (Or.inl hs₁),zero_mul,zero_mul]

end WP.V5.FoundationsRecursionProof
