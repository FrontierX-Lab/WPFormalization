import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace WP.V5.Spectral.ZeroCuspTransfer
open Polynomial Finset Real

lemma nat_cast_sub_abs_ge_one (i j : ℕ) (hne : i≠j) : (1:ℝ) ≤ |(i:ℝ)-(j:ℝ)| := by
  rcases lt_or_gt_of_ne hne with hij|hji
  · have hn : i+1 ≤ j := by omega
    have hr : (i:ℝ)+1 ≤ j := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hn : j+1 ≤ i := by omega
    have hr : (j:ℝ)+1 ≤ i := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Honest finite-dimensional extrapolation from positive integer nodes.
No assumed coefficient or tail bound is hidden in the polynomial data. -/
theorem polynomial_zero_bound_from_positive (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ k∈Icc 1 (d+1),|p.eval (k:ℝ)| ≤ B) :
    |p.eval 0| ≤ (d+1:ℝ)^(d+1)*B := by
  let v : Fin (d+1) → ℝ := fun i=>(i.val:ℝ)+1
  have hvinj : Set.InjOn v (univ : Finset (Fin (d+1))) := by
    intro i _ j _ he
    apply Fin.ext
    have hh : (i.val:ℝ)=(j.val:ℝ) := by dsimp [v] at he;linarith
    exact_mod_cast hh
  have hdegree : p.degree < (univ : Finset (Fin (d+1))).card := by
    have hn : p.natDegree < d+1 := by omega
    have hw : (p.natDegree : WithBot ℕ) < ((d+1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hn
    simpa only [card_univ,Fintype.card_fin] using degree_le_natDegree.trans_lt hw
  have hb (i : Fin (d+1)) : |(Lagrange.basis univ v i).eval 0| ≤ (d+1:ℝ)^d := by
    have heach (j : Fin (d+1)) (hj : j∈(univ : Finset (Fin (d+1))).erase i) :
        |(Lagrange.basisDivisor (v i) (v j)).eval 0| ≤ (d+1:ℝ) := by
      have hji : j≠i := (mem_erase.mp hj).1
      have hval : |v j| ≤ (d+1:ℝ) := by
        have hjd : j.val ≤ d := by have hh:=j.isLt;omega
        have hjr : (j.val:ℝ) ≤ d := by exact_mod_cast hjd
        dsimp [v]
        rw [abs_of_nonneg (by positivity)]
        linarith
      have hden : (1:ℝ) ≤ |v i-v j| := by
        have hne : i.val≠j.val := by intro he;exact hji (Fin.ext he.symm)
        simpa only [v,add_sub_add_right_eq_sub] using nat_cast_sub_abs_ge_one i.val j.val hne
      have hinv : |v i-v j|⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hden)).mpr hden
      simp only [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_sub,Polynomial.eval_X,zero_sub,abs_mul,abs_inv,abs_neg]
      exact (mul_le_mul hinv hval (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp only [Lagrange.basis,Polynomial.eval_prod,abs_prod]
    calc
      _  ≤  ∏ _j∈(univ : Finset (Fin (d+1))).erase i,(d+1:ℝ) :=
        prod_le_prod₀ (fun j _=>abs_nonneg _) heach
      _ = _ := by simp
  have he := congrArg (Polynomial.eval (0:ℝ)) (Lagrange.eq_interpolate hvinj hdegree)
  simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at he
  rw [he]
  calc
    _  ≤  ∑ i : Fin (d+1), |p.eval (v i)*(Lagrange.basis univ v i).eval 0| := abs_sum_le_sum_abs _ _
    _  ≤  ∑ _i : Fin (d+1), B*(d+1:ℝ)^d := by
      apply sum_le_sum
      intro i _
      have hi : 1 ≤ i.val+1 ∧ i.val+1 ≤ d+1 := by have hh:=i.isLt;omega
      have hval : |p.eval (v i)| ≤ B := by
        simpa only [v,Nat.cast_add,Nat.cast_one] using hv (i.val+1) (mem_Icc.mpr hi)
      rw [abs_mul]
      exact mul_le_mul hval (hb i) (abs_nonneg _) hB
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ];push_cast;ring

end WP.V5.Spectral.ZeroCuspTransfer
