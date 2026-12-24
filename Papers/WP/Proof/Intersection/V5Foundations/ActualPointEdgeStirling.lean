import Papers.WP.Proof.Intersection.V5Foundations.ActualPointEdgeFactorial
/-! The actual edge sequence is an exact quotient of Mathlib's proved
Stirling sequence; no new asymptotic/classical input is introduced. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPointEdgeProof
open Set Filter WP.Analysis
open scoped Topology

lemma stirling_sequence_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Stirling.stirlingSeq n := by
  unfold Stirling.stirlingSeq
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  positivity

lemma scaled_stirling_log (k g : ℕ) (hk : 1 ≤ k) (hg : 1 ≤ g) :
    Real.log (Stirling.stirlingSeq (k*g)) = Real.log ((k*g).factorial:ℝ)-
      (Real.log 2+Real.log (k:ℝ)+Real.log (g:ℝ))/2-
      (k:ℝ)*(g:ℝ)*(Real.log (k:ℝ)+Real.log (g:ℝ)-1) := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have hg0 : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
  rw [Stirling.log_stirlingSeq_formula]
  push_cast
  rw [Real.log_div (mul_ne_zero hk0 hg0) (Real.exp_ne_zero 1),Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ)≠0) (mul_ne_zero hk0 hg0),Real.log_mul hk0 hg0]
  ring

lemma point_edge_stirling_log (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    Real.log (pointEdge P g) = Real.log (Stirling.stirlingSeq (6*g))-
      Real.log (Stirling.stirlingSeq (3*g))-Real.log (Stirling.stirlingSeq (2*g))-
        Real.log (Stirling.stirlingSeq g) := by
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  rw [point_edge_factorial P g hg]
  rw [Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_mul (by positivity : (2*(g:ℝ))≠0) (by positivity : ((6*g).factorial:ℝ)≠0),
    Real.log_mul (by positivity : (432:ℝ)^g*((3*g).factorial:ℝ)*((2*g).factorial:ℝ)≠0) (by positivity : (g.factorial:ℝ)≠0),
    Real.log_mul (by positivity : (432:ℝ)^g*((3*g).factorial:ℝ)≠0) (by positivity : ((2*g).factorial:ℝ)≠0),
    Real.log_mul (by positivity : (432:ℝ)^g≠0) (by positivity : ((3*g).factorial:ℝ)≠0),Real.log_pow]
  rw [scaled_stirling_log 6 g (by norm_num) hg,scaled_stirling_log 3 g (by norm_num) hg,
    scaled_stirling_log 2 g (by norm_num) hg]
  have hgS := scaled_stirling_log 1 g (by norm_num) hg
  simp only [one_mul,Real.log_one,zero_add,Nat.cast_one] at hgS
  rw [hgS]
  have h6 : Real.log (6:ℝ)=Real.log 2+Real.log 3 := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h432 : Real.log (432:ℝ)=4*Real.log 2+3*Real.log 3 := by
    rw [show (432:ℝ)=2^4*3^3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hgR.ne']
  push_cast
  rw [h6,h432]
  ring

lemma point_edge_stirling_exact (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    pointEdge P g = Stirling.stirlingSeq (6*g)/
      (Stirling.stirlingSeq (3*g)*Stirling.stirlingSeq (2*g)*Stirling.stirlingSeq g) := by
  have hs6 := stirling_sequence_pos (6*g) (by omega)
  have hs3 := stirling_sequence_pos (3*g) (by omega)
  have hs2 := stirling_sequence_pos (2*g) (by omega)
  have hs1 := stirling_sequence_pos g hg
  apply Real.log_injOn_pos (point_edge_pos P g hg)
    (show 0 < Stirling.stirlingSeq (6*g)/(Stirling.stirlingSeq (3*g)*Stirling.stirlingSeq (2*g)*Stirling.stirlingSeq g) from
      div_pos hs6 (mul_pos (mul_pos hs3 hs2) hs1))
  rw [Real.log_div hs6.ne' (by positivity),Real.log_mul (mul_pos hs3 hs2).ne' hs1.ne',
    Real.log_mul hs3.ne' hs2.ne']
  rw [point_edge_stirling_log P g hg]
  ring

end WP.V5.FoundationsPointEdgeProof
