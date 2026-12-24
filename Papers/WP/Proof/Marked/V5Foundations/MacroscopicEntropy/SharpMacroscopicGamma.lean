import Papers.WP.Proof.Marked.V5Foundations.MacroscopicEntropy.SharpMacroscopicBinomial
import Papers.WP.Proof.Statements.Basic
import Papers.WP.Proof.Analysis.SeparatingFiniteAlgebra
/-! Polynomial factorial shifts preserve the exact binomial entropy exponent.
All comparisons are at actual integral Gamma arguments. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsMacroscopicEntropyProof
open WP Set Filter
open scoped Topology

lemma factorial_add_pow_bound (n p M:ℕ) (hM:n+p ≤ M) :
    ((n+p).factorial:ℝ) ≤ (n.factorial:ℝ)*(M:ℝ)^p := by
  have he := Nat.factorial_mul_ascFactorial n p
  have hb := (Nat.ascFactorial_le_pow_add n p).trans (Nat.pow_le_pow_left hM p)
  have h := Nat.mul_le_mul_left n.factorial hb
  rw [he] at h
  exact_mod_cast h

lemma actual_gamma_pair_binomial_bound (g p j s c:ℕ) (hg:4 ≤ g) (hp:2 ≤ p)
    (hj:2 ≤ j) (hjhalf:2*j ≤ g) (hs:s < p) (hc:c=1 ∨ c=2) :
    Real.Gamma (complexity j (s+c):ℝ)*Real.Gamma (complexity (g-j) (p-s):ℝ)/
      Real.Gamma (complexity g p:ℝ) ≤
        (2*(g:ℝ)+p)^(2*p+1)/((2*g).choose (2*j):ℝ) := by
  have hcp : 1 ≤ c := by rcases hc with rfl|rfl <;> omega
  have hc2 : c ≤ 2 := by rcases hc with rfl|rfl <;> omega
  have hst1 : 1 ≤ complexity j (s+c) := by unfold complexity;omega
  have hst2 : 1 ≤ complexity (g-j) (p-s) := by unfold complexity;omega
  have hst : 1 ≤ complexity g p := by unfold complexity;omega
  rw [WP.Analysis.gamma_nat_eq_pred_factorial _ hst1,
    WP.Analysis.gamma_nat_eq_pred_factorial _ hst2,WP.Analysis.gamma_nat_eq_pred_factorial _ hst]
  let M := 2*g+p
  have hf1 : ((complexity j (s+c)-1).factorial:ℝ) ≤ ((2*j).factorial:ℝ)*(M:ℝ)^p := by
    apply le_trans _ (factorial_add_pow_bound (2*j) p M (by dsimp [M];omega))
    exact_mod_cast Nat.factorial_le (show complexity j (s+c)-1 ≤ 2*j+p by unfold complexity;omega)
  have hf2 : ((complexity (g-j) (p-s)-1).factorial:ℝ) ≤ ((2*(g-j)).factorial:ℝ)*(M:ℝ)^p := by
    apply le_trans _ (factorial_add_pow_bound (2*(g-j)) p M (by dsimp [M];omega))
    exact_mod_cast Nat.factorial_le (show complexity (g-j) (p-s)-1 ≤ 2*(g-j)+p by unfold complexity;omega)
  have hfd : ((2*g-1).factorial:ℝ) ≤ ((complexity g p-1).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (show 2*g-1 ≤ complexity g p-1 by unfold complexity;omega)
  have hcpos : (0:ℝ) < (2*g).choose (2*j) := by exact_mod_cast Nat.choose_pos (show 2*j ≤ 2*g by omega)
  have hfact : ((2*g).choose (2*j):ℝ)*((2*j).factorial:ℝ)*((2*(g-j)).factorial:ℝ)=
      (2*(g:ℝ))*((2*g-1).factorial:ℝ) := by
    have he := Nat.choose_mul_factorial_mul_factorial (show 2*j ≤ 2*g by omega)
    have hsub : 2*g-2*j=2*(g-j) := by omega
    rw [hsub] at he
    have hn : 2*g=(2*g-1)+1 := by omega
    nth_rw 2 [hn] at he
    rw [Nat.factorial_succ] at he
    have hcast := congrArg (fun n:ℕ => (n:ℝ)) he
    push_cast at hcast
    have hN : ((2*g-1:ℕ):ℝ)+1=2*(g:ℝ) := by exact_mod_cast hn.symm
    rw [hN] at hcast
    exact hcast
  have hratio : ((2*j).factorial:ℝ)*((2*(g-j)).factorial:ℝ)/((2*g-1).factorial:ℝ)=
      (2*(g:ℝ))/((2*g).choose (2*j):ℝ) := by
    apply (div_eq_div_iff (by positivity) hcpos.ne').mpr
    nlinarith [hfact]
  have hmul := mul_le_mul hf1 hf2 (by positivity) (by positivity)
  have hd := div_le_div_of_nonneg_left (by positivity :
      (0:ℝ) ≤ ((2*j).factorial:ℝ)*(M:ℝ)^p*(((2*(g-j)).factorial:ℝ)*(M:ℝ)^p))
    (by positivity : (0:ℝ) < ((2*g-1).factorial:ℝ)) hfd
  calc
    _ ≤ (((2*j).factorial:ℝ)*(M:ℝ)^p*(((2*(g-j)).factorial:ℝ)*(M:ℝ)^p))/((2*g-1).factorial:ℝ) :=
      (div_le_div_of_nonneg_right hmul (by positivity)).trans hd
    _ = (M:ℝ)^(2*p)*(((2*j).factorial:ℝ)*((2*(g-j)).factorial:ℝ)/((2*g-1).factorial:ℝ)) := by ring
    _ = (M:ℝ)^(2*p)*(2*(g:ℝ)/((2*g).choose (2*j):ℝ)) := by rw [hratio]
    _ ≤ (M:ℝ)^(2*p)*((M:ℝ)/((2*g).choose (2*j):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right (b := (M:ℝ)) (c := ((2*g).choose (2*j):ℝ)) _ hcpos.le
      dsimp [M];push_cast;linarith [show (0:ℝ) ≤ (p:ℝ) from Nat.cast_nonneg p]
    _ = _ := by dsimp [M];push_cast;rw [pow_succ];ring

lemma actual_gamma_pair_log_entropy (g p j s c:ℕ) (hg:4 ≤ g) (hp:2 ≤ p)
    (hj:2 ≤ j) (hjhalf:2*j ≤ g) (hs:s < p) (hc:c=1 ∨ c=2) :
    Real.log (Real.Gamma (complexity j (s+c):ℝ)*Real.Gamma (complexity (g-j) (p-s):ℝ)/
      Real.Gamma (complexity g p:ℝ)) ≤
      -2*(g:ℝ)*(-((j:ℝ)/(g:ℝ))*Real.log ((j:ℝ)/(g:ℝ))-
        (1-(j:ℝ)/(g:ℝ))*Real.log (1-(j:ℝ)/(g:ℝ)))+
          (2*(p:ℝ)+2)*Real.log (2*(g:ℝ)+p)+3 := by
  have hcp : 1 ≤ c := by rcases hc with rfl|rfl <;> omega
  have hΓ1 : 0 < Real.Gamma (complexity j (s+c):ℝ) := Real.Gamma_pos_of_pos (by
    exact_mod_cast (show 0 < complexity j (s+c) by unfold complexity;omega))
  have hΓ2 : 0 < Real.Gamma (complexity (g-j) (p-s):ℝ) := Real.Gamma_pos_of_pos (by
    exact_mod_cast (show 0 < complexity (g-j) (p-s) by unfold complexity;omega))
  have hΓ : 0 < Real.Gamma (complexity g p:ℝ) := Real.Gamma_pos_of_pos (by
    exact_mod_cast (show 0 < complexity g p by unfold complexity;omega))
  have hcpos : (0:ℝ) < (2*g).choose (2*j) := by exact_mod_cast Nat.choose_pos (show 2*j ≤ 2*g by omega)
  have hM : 0 < 2*(g:ℝ)+p := by positivity
  have hl := Real.log_le_log (div_pos (mul_pos hΓ1 hΓ2) hΓ)
    (actual_gamma_pair_binomial_bound g p j s c hg hp hj hjhalf hs hc)
  rw [Real.log_div (pow_ne_zero _ hM.ne') hcpos.ne',Real.log_pow] at hl
  have he := log_choose_two_genus_entropy g j (by omega) hjhalf
  have hlogj : Real.log (2*(j:ℝ)+1) ≤ Real.log (2*(g:ℝ)+p) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2*j+1 ≤ 2*g+p by omega)
  have hlogM : 0 ≤ Real.log (2*(g:ℝ)+p) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ 2*g+p by omega))
  push_cast at hl
  nlinarith

end WP.V5.FoundationsMacroscopicEntropyProof
