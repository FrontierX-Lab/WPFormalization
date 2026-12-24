import Papers.WP.Proof.Analysis.GammaConvolutionBound
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open Finset

lemma factorial_product_le (x y : ℕ) : (x.factorial:ℝ)*y.factorial ≤ (x+y).factorial := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (x+y))
    (Nat.factorial_mul_factorial_dvd_factorial_add x y)

/-- Moving mass to the cap increases a factorial product. -/
lemma factorial_pair_cap (x y K : ℕ) (hx : x ≤ K) (hy : y ≤ K) (hK : K ≤ x+y) :
    (x.factorial:ℝ)*y.factorial ≤ (K.factorial:ℝ)*(x+y-K).factorial := by
  have h := WP.Analysis.Gamma_mul_reflection_le_endpoints
    ((x+y-K:ℕ)+1:ℝ) ((K:ℝ)+1) ((x:ℝ)+1) (by positivity)
    (by
      have hsub : x+y-K ≤ x := by omega
      have hcast : ((x+y-K:ℕ):ℝ) ≤ x := by exact_mod_cast hsub
      linarith)
    (by exact_mod_cast Nat.add_le_add_right hx 1)
  have hid : ((x+y-K:ℕ):ℝ)+1+((K:ℝ)+1)-((x:ℝ)+1) = (y:ℝ)+1 := by
    rw [Nat.cast_sub hK,Nat.cast_add]
    ring
  rw [hid,Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial] at h
  simpa only [mul_comm] using h

lemma factorial_product_cap_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ) (K : ℕ)
    (hf : ∀ i ∈ s, f i ≤ K) (ht : ∑ i ∈ s, f i ≤ 2*K) :
    (∏ i ∈ s, (f i).factorial:ℝ) ≤
      if (∑ i ∈ s, f i) ≤ K then ((∑ i ∈ s, f i).factorial:ℝ)
      else (K.factorial:ℝ)*((∑ i ∈ s, f i)-K).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ≤ K := fun i hi => hf i (mem_insert_of_mem hi)
    have hfa : f a ≤ K := hf a (mem_insert_self _ _)
    have htotal : f a+∑i∈s,f i ≤ 2*K := by simpa only [sum_insert ha] using ht
    have hs : ∑i∈s,f i ≤ 2*K := by omega
    have hi := mul_le_mul_of_nonneg_left (ih hfs hs) (Nat.cast_nonneg (f a).factorial (α:=ℝ))
    rw [prod_insert ha,sum_insert ha]
    split_ifs with hsum
    · have hsK : (∑i∈s,f i) ≤ K := by omega
      rw [ite_eq_left hsK] at hi
      exact hi.trans (factorial_product_le _ _)
    · by_cases hsK : (∑i∈s,f i) ≤ K
      · rw [ite_eq_left hsK] at hi
        exact hi.trans (factorial_pair_cap _ _ K hfa hsK (by omega))
      · rw [ite_eq_right hsK] at hi
        have hp := factorial_product_le (f a) ((∑i∈s,f i)-K)
        have he : f a+((∑i∈s,f i)-K) = f a+∑i∈s,f i-K := by omega
        rw [he] at hp
        exact hi.trans (by
          have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K.factorial (α:=ℝ))
          convert hh using 1; ring)

/-- Source capped factorial inequality, with its full finite-family range. -/
theorem factorial_product_capped {ι : Type*} (s : Finset ι) (f : ι → ℕ) (N J : ℕ)
    (hJ : 2*J ≤ N) (hf : ∀ i ∈ s, f i ≤ N-J) (hs : ∑i∈s,f i ≤ N) :
    (∏ i ∈ s, (f i).factorial:ℝ) ≤ ((N-J).factorial:ℝ)*J.factorial := by
  have hN : N ≤ 2*(N-J) := by omega
  have h := factorial_product_cap_aux s f (N-J) hf (hs.trans hN)
  split_ifs at h with hc
  · refine h.trans ?_
    have hm : ((∑i∈s,f i).factorial:ℝ) ≤ (N-J).factorial := by exact_mod_cast Nat.factorial_le hc
    have hp : (1:ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_pos J
    exact hm.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hp)
  · refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.factorial_le (show (∑i∈s,f i)-(N-J) ≤ J by omega)

end WP.V5.Spectral.RawFollowup
