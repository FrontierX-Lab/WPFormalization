import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedSeries
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.PolynomialConvolution

/-! Exact finite beta/Catalan evaluation of every convolution block. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP Set MeasureTheory Finset

def convolutionBlock (n:ℕ) (y:ℂ) (θ t:ℝ) : ℂ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,markedTerm ij.1 y t*markedTerm ij.2 y (θ-t)

def convolutionMonomial (n:ℕ) (y:ℂ) (θ:ℝ) : ℂ :=
  (-1:ℂ)^n*y^(n+2)*(θ:ℂ)^(2*n+1)/((2*n+1).factorial:ℂ)

lemma catalan_complex_factorial (n:ℕ) :
    (catalan n:ℂ)=((2*n).factorial:ℂ)/((n.factorial:ℂ)*((n+1).factorial:ℂ)) := by
  have h:=congrArg Complex.ofReal (catalan_real_factorial n)
  push_cast at h
  exact h

lemma marked_pair_continuous (i j:ℕ) (y:ℂ) (θ:ℝ) :
    Continuous (fun t:ℝ=>markedTerm i y t*markedTerm j y (θ-t)) :=
  (markedTerm_continuous i y).mul ((markedTerm_continuous j y).comp (continuous_const.sub continuous_id))

lemma marked_pair_integral (i j:ℕ) (y:ℂ) (θ:ℝ) (hθ:0 ≤ θ) :
    (∫ t:ℝ in 0..θ,markedTerm i y t*markedTerm j y (θ-t))=
      convolutionMonomial (i+j) y θ*(catalan i:ℂ)*(catalan j:ℂ) := by
  let A:ℂ:=(-1:ℂ)^i*y^(i+1)/((i.factorial:ℂ)*((i+1).factorial:ℂ))
  let B:ℂ:=(-1:ℂ)^j*y^(j+1)/((j.factorial:ℂ)*((j+1).factorial:ℂ))
  have he:(fun t:ℝ=>markedTerm i y t*markedTerm j y (θ-t))=
      fun t:ℝ=>(A*B)*((t:ℂ)^(2*i)*((θ-t:ℝ):ℂ)^(2*j)) := by
    funext t
    unfold markedTerm
    dsimp only [A,B]
    ring
  rw [he,intervalIntegral.integral_const_mul,monomial_interval_convolution (2*i) (2*j) θ hθ,
    catalan_complex_factorial,catalan_complex_factorial]
  unfold convolutionMonomial
  dsimp only [A,B]
  rw [show 2*i+2*j+1=2*(i+j)+1 by omega]
  have hy:y^(i+1)*y^(j+1)=y^(i+j+2) := by rw [←pow_add];congr 1;omega
  have hs:(-1:ℂ)^i*(-1:ℂ)^j=(-1:ℂ)^(i+j):=by rw [pow_add]
  field_simp
  linear_combination ((2*i).factorial:ℂ)*((2*j).factorial:ℂ)*
    (θ:ℂ)^(2*(i+j)+1)*(hy*((-1:ℂ)^i*(-1:ℂ)^j)+y^(i+j+2)*hs)

lemma convolutionBlock_continuous (n:ℕ) (y:ℂ) (θ:ℝ) :
    Continuous (convolutionBlock n y θ) := by
  unfold convolutionBlock
  exact continuous_finsetSum _ (fun ij _=>marked_pair_continuous ij.1 ij.2 y θ)

lemma convolutionBlock_integral (n:ℕ) (y:ℂ) (θ:ℝ) (hθ:0 ≤ θ) :
    (∫ t:ℝ in 0..θ,convolutionBlock n y θ t)=
      convolutionMonomial n y θ*(catalan (n+1):ℂ) := by
  unfold convolutionBlock
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [marked_pair_integral _ _ y θ hθ]
    have he:(∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        convolutionMonomial (ij.1+ij.2) y θ*(catalan ij.1:ℂ)*(catalan ij.2:ℂ))=
        convolutionMonomial n y θ*∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,(catalan ij.1:ℂ)*(catalan ij.2:ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
      ring
    rw [he]
    congr 1
    exact_mod_cast (catalan_succ' n).symm
  · intro ij _
    exact (marked_pair_continuous ij.1 ij.2 y θ).intervalIntegrable 0 θ

lemma convolutionBlock_integral_coefficient (n:ℕ) (y:ℂ) (θ:ℝ) (hθ:0 ≤ θ) :
    (∫ t:ℝ in 0..θ,convolutionBlock n y θ t)=
      (2*(θ:ℂ)*y^2)*((-1:ℂ)^n*((θ:ℂ)^2*y)^n/
        ((n.factorial:ℂ)*((n+2).factorial:ℂ))) := by
  rw [convolutionBlock_integral n y θ hθ,catalan_complex_factorial]
  unfold convolutionMonomial
  have hA:(2*(n+1)).factorial=(2*n+2)*(2*n+1).factorial := by
    rw [show 2*(n+1)=(2*n+1)+1 by omega,Nat.factorial_succ]
  have hB:(n+1).factorial=(n+1)*n.factorial:=Nat.factorial_succ n
  rw [hA,hB]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow,←pow_mul]
  have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hf2:((n+2).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n+2)
  have hfA:((2*n+1).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (2*n+1)
  field_simp [hf,hf2,hfA]
  simp only [pow_succ]
  ring

end WP.V5.Brownian.BC.CoefficientRoot
