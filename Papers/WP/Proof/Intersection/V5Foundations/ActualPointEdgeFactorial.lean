import Papers.WP.Proof.Intersection.PrimitivePointBounds
import Papers.WP.Proof.Intersection.PrimitiveGenusTwo
import Math.Analysis.StirlingBounds
import Papers.WP.Proof.Analysis.BoundaryBetaMoment
/-! Exact factorial normalization of the actual Appendix B edge sequence. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPointEdgeProof
open Set Filter WP.Analysis
open scoped Topology

lemma odd_previous_factorial (n : ℕ) (hn : 1 ≤ n) :
    n.factorial*oddFactorial (n-1)*2^n = (2*n).factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h : k.factorial*oddFactorial k*2^k=(2*k+1).factorial := by
    exact_mod_cast oddFactorial_factorial k
  rw [Nat.factorial_succ,pow_succ]
  calc
    (k+1)*k.factorial*oddFactorial k*(2^k*2) = 2*(k+1)*(k.factorial*oddFactorial k*2^k) := by ring
    _ = 2*(k+1)*(2*k+1).factorial := by rw [h]
    _ = (2*(k+1)).factorial := by
      conv_rhs => rw [show 2*(k+1)=(2*k+1)+1 by omega,Nat.factorial_succ]
      ring

lemma point_edge_factorial (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    pointEdge P g = (2*(g:ℝ))*( (6*g).factorial:ℝ) /
      ((432:ℝ)^g*((3*g).factorial:ℝ)*((2*g).factorial:ℝ)*(g.factorial:ℝ)) := by
  have ho : ((3*g).factorial:ℝ)*(oddFactorial (3*g-1):ℝ)*(2:ℝ)^(3*g) = ((6*g).factorial:ℝ) := by
    have h := odd_previous_factorial (3*g) (by omega)
    rw [show 2*(3*g)=6*g by omega] at h
    exact_mod_cast h
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hG : Real.Gamma (2*g:ℕ) ≠ 0 := (Real.Gamma_pos_of_pos (by exact_mod_cast (show 0<2*g by omega))).ne'
  have hfac : ((2*g).factorial:ℝ) = (2*(g:ℝ))*Real.Gamma (2*g:ℕ) := by
    rw [←Real.Gamma_nat_eq_factorial,Real.Gamma_add_one (by exact_mod_cast (show 2*g≠0 by omega))]
    push_cast
    rfl
  rw [pointEdge_formula P g hg,←ho,hfac]
  have hp : (432:ℝ)^g = (3:ℝ)^(2*g)*(24:ℝ)^g*(2:ℝ)^(3*g)/(4:ℝ)^g := by
    rw [pow_mul,pow_mul,←mul_pow,←mul_pow,←div_pow]
    norm_num
  rw [hp]
  field_simp

lemma point_edge_pos (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) : 0 < pointEdge P g := by
  rw [point_edge_factorial P g hg]
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  positivity

lemma point_edge_initial_values (P : PsiTheory) :
    pureC P 1 [0,2] = 5/18 ∧ pureC P 1 [0,0,3] = 35/108 ∧
      pureC P 1 [0,0,2,2] = 25/81 := by
  constructor
  · simpa only [pointEdge] using pointEdge_initial P
  · constructor <;> norm_num [pureC,pure,complexity,oddFactorial,Finset.prod_range_succ,
      psi_1_0_0_3,psi_1_0_0_2_2]

end WP.V5.FoundationsPointEdgeProof
