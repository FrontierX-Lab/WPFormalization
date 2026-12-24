import Papers.WP.Proof.Intersection.V5Foundations.ActualGenusZeroKdV
import Papers.WP.Proof.HigherOrder.BackgroundKdV
/-! The actual finite exponential background transforms the genus-zero
ordered descendant split, with no genus-minus-one object substituted. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsAllGenusKdVProof

lemma background_zero_kdv_tail (P : PsiTheory) (p : ℕ) (hp : 2 ≤ p)
    {N : ℕ} (l : Fin N → ℕ) :
    P.psi 0 (1 :: List.replicate (p-1) 0 ++ (backgroundDegrees l).map Int.ofNat) =
      (1/2 : ℝ)*∑ I ∈ (Finset.range (List.replicate (p-2) 0 ++ (backgroundDegrees l).map Int.ofNat).length).powerset,
        P.psi 0 (List.replicate 2 0 ++ selected (List.replicate (p-2) 0 ++ (backgroundDegrees l).map Int.ofNat) I)*
          P.psi 0 (List.replicate 2 0 ++ selected (List.replicate (p-2) 0 ++ (backgroundDegrees l).map Int.ofNat)
            ((Finset.range (List.replicate (p-2) 0 ++ (backgroundDegrees l).map Int.ofNat).length) \ I)) := by
  have he := genus_zero_first_kdv_descendants P
    (List.replicate (p-2) 0 ++ (backgroundDegrees l).map Int.ofNat)
  have htail : (1 : ℤ) :: List.replicate (p-1) 0 ++ (backgroundDegrees l).map Int.ofNat =
      1 :: 0 :: (List.replicate (p-2) 0 ++ (backgroundDegrees l).map Int.ofNat) := by
    rw [show p-1 = (p-2)+1 by omega,List.replicate_succ]
    rfl
  rwa [←htail] at he

lemma finite_background_zero_kdv (P : PsiTheory) (p : ℕ) (hp : 2 ≤ p)
    {N B M : ℕ} (hM : M ≤ B) (t : Fin N → ℝ) :
    finiteBackgroundAmplitude P 0 (1 :: List.replicate (p-1) 0) B M t =
      (3/2 : ℝ)*∑ s ∈ Finset.range (p-1), (Nat.choose (p-2) s : ℝ)*
        ∑ k ∈ Finset.range (M+1),
          finiteBackgroundAmplitude P 0 (List.replicate (s+2) 0) B k t *
            finiteBackgroundAmplitude P 0 (List.replicate (p-s) 0) B (M-k) t := by
  rw [finiteBackgroundAmplitude_one_zeros]
  simp_rw [background_zero_kdv_tail P p hp]
  have hsplit := finite_background_zero_split P 0 0 (p-2) hM t
  have hscale (a b : ℝ) : a*((1/2:ℝ)*b)=(1/2:ℝ)*(a*b) := by ring
  simp_rw [hscale]
  rw [←Finset.mul_sum,hsplit]
  rw [show p-2+1 = p-1 by omega]
  have htuple (s : ℕ) (hs : s ∈ Finset.range (p-1)) : p-2-s+2 = p-s := by
    have hh := Finset.mem_range.mp hs
    omega
  have he :
      (∑ s ∈ Finset.range (p-1), (Nat.choose (p-2) s : ℝ)*
        ∑ k ∈ Finset.range (M+1),
          finiteBackgroundAmplitude P 0 (List.replicate (s+2) 0) B k t *
            finiteBackgroundAmplitude P 0 (List.replicate (p-2-s+2) 0) B (M-k) t) =
      (∑ s ∈ Finset.range (p-1), (Nat.choose (p-2) s : ℝ)*
        ∑ k ∈ Finset.range (M+1),
          finiteBackgroundAmplitude P 0 (List.replicate (s+2) 0) B k t *
            finiteBackgroundAmplitude P 0 (List.replicate (p-s) 0) B (M-k) t) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [htuple s hs]
  rw [he]
  ring

end WP.V5.FoundationsAllGenusKdVProof
