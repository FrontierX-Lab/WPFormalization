import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentSeries
import Mathlib.Algebra.Order.Ring.Pow

noncomputable section
set_option autoImplicit false
namespace WP.V5.DensePositiveMoments
open Set Filter
open scoped Topology

/-- A pointwise geometric bound used on the paper's actual positive series. -/
theorem geometric_index_bound (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    ((j : ℝ)+1)*q^j ≤ 1/(1-q) := by
  have hqn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_pos hq.1] using hq.2
  have hs := summable_geometric_of_norm_lt_one hqn
  calc
    _ = ∑ i ∈ Finset.range (j+1),q^j := by simp
    _ ≤ ∑ i ∈ Finset.range (j+1),q^i := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_of_le_one hq.1.le hq.2.le (by have := Finset.mem_range.mp hi;omega)
    _ ≤ ∑' i : ℕ,q^i := hs.sum_le_tsum _ (fun i _ => pow_nonneg hq.1.le i)
    _ = _ := by simpa only [one_div] using tsum_geometric_of_norm_lt_one hqn

/-- For any real order p>=0, an optimal (1-r)^(-p) pointwise bound. N is
chosen before r,j and can be any integer >=max(2,p). This is a small
numerical estimate, not a Source assumption on the paper's moments. -/
theorem rpow_geometric_bound (p : ℝ) (hp : 0 ≤ p) (N : ℕ) (hN : 2 ≤ N)
    (hpN : p ≤ (N : ℝ)) (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (j : ℕ) :
    ((j : ℝ)+1)^p*r^j ≤ ((N : ℝ)/(1-r))^p := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  let q := 1-(1-r)/(N : ℝ)
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [q]
    constructor
    · apply sub_pos.mpr
      apply (div_lt_one hNp).mpr
      linarith [hr.1]
    · exact sub_lt_self _ (div_pos (sub_pos.mpr hr.2) hNp)
  have hBern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ q by linarith [hq.1]) N
  have hrq : r ≤ q^N := by
    have he : 1+(N : ℝ)*(q-1)=r := by dsimp only [q];field_simp [hNp.ne'];ring
    simpa only [he] using hBern
  have hrj : r^j ≤ (q^j)^N := by
    have hh := pow_le_pow_left₀ hr.1 hrq j
    simpa only [← pow_mul,Nat.mul_comm N j] using hh
  have hNj : (q^j)^N ≤ (q^j)^p := by
    calc
      _ = (q^j)^(N : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (pow_pos hq.1 j) (pow_le_one₀ hq.1.le hq.2.le) hpN
  have hgeom := geometric_index_bound q hq j
  calc
    _ ≤ ((j : ℝ)+1)^p*(q^j)^p :=
      mul_le_mul_of_nonneg_left (hrj.trans hNj) (Real.rpow_nonneg (by positivity) _)
    _ = (((j : ℝ)+1)*q^j)^p := (Real.mul_rpow (by positivity) (pow_nonneg hq.1.le _)).symm
    _ ≤ (1/(1-q))^p := Real.rpow_le_rpow (mul_nonneg (by positivity) (pow_nonneg hq.1.le j)) hgeom hp
    _ = _ := by
      congr 1
      dsimp only [q]
      field_simp [hNp.ne',(sub_pos.mpr hr.2).ne']
      ring

#print axioms geometric_index_bound
#print axioms rpow_geometric_bound
end WP.V5.DensePositiveMoments
