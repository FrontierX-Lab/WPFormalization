import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
open scoped Classical ENNReal
namespace WP.V5.Stage1.OverlapStatistic
universe u v w z

/-- Exact nonnegative ordered-pair expansion/Fubini needed for the ACTUAL
carrier/tuple partition. No summability, finiteness or probability premise. -/
theorem interaction_pair_tsum_expansion {alpha : Type u} {beta : Type v}
    {iota : Type w} {kappa : Type z} (K : alpha→beta→ℝ≥0∞)
    (F : alpha→iota→ℝ≥0∞) (G : beta→kappa→ℝ≥0∞) :
    (∑'a,∑'b,K a b*(∑'i,F a i)*(∑'j,G b j))=
      ∑'i,∑'j,∑'a,∑'b,K a b*F a i*G b j:=by
  have he (a : alpha) (b : beta) :
      K a b*(∑'i,F a i)*(∑'j,G b j)=∑'i,∑'j,K a b*F a i*G b j:=by
    rw [show K a b*(∑'i,F a i)=∑'i,K a b*F a i from ENNReal.tsum_mul_left.symm]
    rw [←ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    exact ENNReal.tsum_mul_left.symm
  calc
    _=∑'a,∑'b,∑'i,∑'j,K a b*F a i*G b j:=by simp_rw [he]
    _=∑'a,∑'i,∑'b,∑'j,K a b*F a i*G b j:=by
      apply tsum_congr
      intro a
      exact ENNReal.tsum_comm
    _=∑'i,∑'a,∑'b,∑'j,K a b*F a i*G b j:=ENNReal.tsum_comm
    _=∑'i,∑'a,∑'j,∑'b,K a b*F a i*G b j:=by
      apply tsum_congr
      intro i
      apply tsum_congr
      intro a
      exact ENNReal.tsum_comm
    _=∑'i,∑'j,∑'a,∑'b,K a b*F a i*G b j:=by
      apply tsum_congr
      intro i
      exact ENNReal.tsum_comm

end WP.V5.Stage1.OverlapStatistic
