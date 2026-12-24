import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ScaledBesselFunctions
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! A quantitative complex zero-free disk for the ACTUAL normalized X/z.
The proof is a direct factorial-series bound; no Bessel zero/product theorem is
needed to place the BC critical value strictly inside this disk. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter
open scoped Topology

def minusSecondTerm (n:ℕ) (z:ℂ) : ℂ :=
  (-1:ℂ)^n*z^n/((n.factorial:ℂ)*((n+1).factorial:ℂ))

lemma minusSecond_hasSum (z:ℂ) :
    HasSum (fun n=>minusSecondTerm n z) (-iteratedDeriv 2 X z) := by
  have hh := (Complex.hasSum_taylorSeries_of_entire
    (iteratedDeriv_X_differentiable 2) 0 z).neg
  convert hh using 1
  ext n
  rw [iteratedDeriv_X_add,show n+2=(n+1)+1 by omega,iteratedDeriv_X_succ_zero]
  simp only [minusSecondTerm,sub_zero,smul_eq_mul,pow_succ]
  ring

lemma minusSecondTerm_norm (n:ℕ) (z:ℂ) :
    ‖minusSecondTerm n z‖=‖z‖^n/((n.factorial:ℝ)*((n+1).factorial:ℝ)) := by
  simp only [minusSecondTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    one_mul,Complex.norm_natCast]

lemma minusSecondTerm_norm_succ (n:ℕ) (z:ℂ) :
    ‖minusSecondTerm (n+1) z‖=‖minusSecondTerm n z‖*
      (‖z‖/((n+1:ℝ)*(n+2:ℝ))) := by
  rw [minusSecondTerm_norm,minusSecondTerm_norm]
  simp only [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma minusSecondTerm_tail_bound (z:ℂ) (hz:‖z‖≤3/2) (n:ℕ) :
    ‖minusSecondTerm (n+2) z‖≤(3/16:ℝ)*(1/8:ℝ)^n := by
  induction n with
  | zero =>
    rw [minusSecondTerm_norm]
    norm_num
    nlinarith [sq_nonneg ‖z‖,norm_nonneg z]
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,minusSecondTerm_norm_succ]
    push_cast
    have hratio : ‖z‖/((n+2+1:ℝ)*(n+2+2:ℝ))≤(1/8:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    calc
      _ ≤ ((3/16:ℝ)*(1/8:ℝ)^n)*(1/8:ℝ) :=
        mul_le_mul ih hratio (by positivity) (by positivity)
      _ = (3/16:ℝ)*(1/8:ℝ)^(n+1) := by rw [pow_succ]; ring

lemma minusSecond_sub_one_bound (z:ℂ) (hz:‖z‖≤3/2) :
    ‖-iteratedDeriv 2 X z-1‖≤(27/28:ℝ) := by
  have hh := (hasSum_nat_add_iff' 2).mpr (minusSecond_hasSum z)
  have htail : ‖-iteratedDeriv 2 X z-(1-z/2)‖≤(3/14:ℝ) := by
    have hs : HasSum (fun n:ℕ => (3/16:ℝ)*(1/8:ℝ)^n) (3/14:ℝ) := by
      convert (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/8:ℝ)‖<1)).mul_left (3/16:ℝ) using 1; norm_num
    have hb := hh.norm_le_of_bounded hs (minusSecondTerm_tail_bound z hz)
    norm_num [Finset.sum_range_succ,minusSecondTerm] at hb
    convert hb using 1
    congr 1
    ring

  calc
    ‖-iteratedDeriv 2 X z-1‖ = ‖(-iteratedDeriv 2 X z-(1-z/2))+(-z/2)‖ := by congr 1; ring
    _ ≤ ‖-iteratedDeriv 2 X z-(1-z/2)‖+‖-z/2‖ := norm_add_le _ _
    _ ≤ (3/14:ℝ)+(3/4:ℝ) := by
      apply add_le_add htail
      simp only [norm_div,norm_neg,Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_right hz (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
    _ = _ := by norm_num

lemma minusSecond_ne_zero_closed_disk (z:ℂ) (hz:‖z‖≤3/2) :
    -iteratedDeriv 2 X z≠0 := by
  intro h
  have hb:=minusSecond_sub_one_bound z hz
  rw [h,zero_sub,norm_neg,norm_one] at hb
  norm_num at hb

end WP.V5.Brownian.BC.CoefficientRoot
