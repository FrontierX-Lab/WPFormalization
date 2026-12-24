import Papers.WP.Proof.Intersection.V5Foundations.ActualZeroBackgroundKdV
import Papers.WP.Proof.HigherOrder.ShiftedKdV
/-! Full stable-genus shifted KdV with the literal negative-genus zero
convention. The small genus-zero dimension is handled separately. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsAllGenusKdVProof
open Set

lemma shifted_zero_kdv_large (P : PsiTheory) (p : ℕ) (hp : 4 ≤ p)
    (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    normalized P 0 (1 :: List.replicate (p-1) 0) Y =
      (3/2:ℝ)*∑ s ∈ Finset.range (p-1), ((p-2).choose s:ℝ)*
        normalized P 0 (List.replicate (s+2) 0) Y *
          normalized P 0 (List.replicate (p-s) 0) Y := by
  let M := dimension 0 p-1
  let t := closedBackgroundTime M Y
  have hMcast : (M:ℤ) = (p:ℤ)-4 := by
    have hnat : M+4=p := by dsimp [M,dimension];omega
    omega
  have hleftdim : (1::List.replicate (p-1) (0:ℤ)).sum+(M:ℤ) =
      3*((0:ℕ):ℤ)-3+(1::List.replicate (p-1) (0:ℤ)).length := by
    simp only [List.sum_cons,List.sum_replicate,add_zero,List.length_cons,List.length_replicate,
      nsmul_zero,Nat.cast_add,Nat.cast_one]
    omega
  have hleft := finiteBackgroundAmplitude_signed_normalized_closed P 0
    (1::List.replicate (p-1) 0) Y hY M M M (by omega) le_rfl hleftdim
  have hl : finiteBackgroundAmplitude P 0 (1::List.replicate (p-1) 0) M M t =
      normalized P 0 (1::List.replicate (p-1) 0) Y := by simpa using hleft
  have hconv (s : ℕ) (hs : s ∈ Finset.range (p-1)) :
      (∑ k ∈ Finset.range (M+1),
        finiteBackgroundAmplitude P 0 (List.replicate (s+2) 0) M k t *
          finiteBackgroundAmplitude P 0 (List.replicate (p-s) 0) M (M-k) t) =
      normalized P 0 (List.replicate (s+2) 0) Y *
        normalized P 0 (List.replicate (p-s) 0) Y := by
    have hs' := Finset.mem_range.mp hs
    have htotal : (List.replicate (s+2) (0:ℤ)).sum+
        (List.replicate (p-s) (0:ℤ)).sum+(M:ℤ) =
        (3*((0:ℕ):ℤ)-3+(List.replicate (s+2) (0:ℤ)).length)+
          (3*((0:ℕ):ℤ)-3+(List.replicate (p-s) (0:ℤ)).length) := by
      simp only [List.sum_replicate,nsmul_zero,List.length_replicate]
      omega
    have he := finiteBackgroundAmplitude_convolution_support_closed P 0 0
      (List.replicate (s+2) 0) (List.replicate (p-s) 0) Y hY M M M (by omega) le_rfl htotal
    simpa using he
  have he := finite_background_zero_kdv P p (by omega) (M:=M) (B:=M) le_rfl t
  rw [hl] at he
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [hconv s hs]
  ring

lemma shifted_zero_kdv_small (P : PsiTheory) (Y : ℝ) :
    normalized P 0 (1::List.replicate (3-1) 0) Y =
      (3/2:ℝ)*∑ s ∈ Finset.range (3-1), ((3-2).choose s:ℝ)*
        normalized P 0 (List.replicate (s+2) 0) Y *
          normalized P 0 (List.replicate (3-s) 0) Y := by
  have hl : normalized P 0 (1::List.replicate (3-1) 0) Y = 0 := by
    exact normalized_excess P 0 _ Y (by norm_num [dimension])
  rw [hl]
  have hz : (∑ s ∈ Finset.range (3-1), ((3-2).choose s:ℝ)*
        normalized P 0 (List.replicate (s+2) 0) Y *
          normalized P 0 (List.replicate (3-s) 0) Y) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hs' := Finset.mem_range.mp hs
    by_cases hs0 : s=0
    · subst s
      rw [normalized_unstable P 0 (List.replicate (0+2) 0) Y (by simp [Stable]),mul_zero,zero_mul]
    · have hs1 : s=1 := by omega
      subst s
      rw [normalized_unstable P 0 (List.replicate (3-1) 0) Y (by simp [Stable]),mul_zero]
  rw [hz,mul_zero]

theorem shifted_kdv_all_stable_genera_proved (P : PsiTheory) (g p : ℕ)
    (hp : 2 ≤ p) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    normalized P g (1::List.replicate (p-1) 0) Y =
      (if g=0 then 0 else normalized P (g-1) (List.replicate (p+2) 0) Y/4) +
      3/2*∑ j ∈ Finset.range (g+1), ∑ s ∈ Finset.range (p-1),
        ((p-2).choose s:ℝ)*normalized P j (List.replicate (s+2) 0) Y *
          normalized P (g-j) (List.replicate (p-s) 0) Y := by
  by_cases hg : g=0
  · subst g
    have hp3 : 3 ≤ p := by unfold Stable at hs;omega
    have he : normalized P 0 (1::List.replicate (p-1) 0) Y =
      (3/2:ℝ)*∑ s ∈ Finset.range (p-1), ((p-2).choose s:ℝ)*
        normalized P 0 (List.replicate (s+2) 0) Y *
          normalized P 0 (List.replicate (p-s) 0) Y := by
      by_cases hp4 : 4 ≤ p
      · exact shifted_zero_kdv_large P p hp4 Y hY
      · have heq : p=3 := by omega
        subst p
        exact shifted_zero_kdv_small P Y
    simpa only [Nat.zero_add,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Nat.sub_self,ite_true] using he
  · rw [ite_eq_right hg]
    exact shifted_kdv_proof P g p (by omega) hp Y hY

end WP.V5.FoundationsAllGenusKdVProof
