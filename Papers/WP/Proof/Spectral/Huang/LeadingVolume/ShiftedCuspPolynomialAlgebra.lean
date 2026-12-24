import Papers.WP.Proof.Marked.CuspPolynomialSums
import Papers.WP.Proof.HigherOrder.V5UnmarkedShiftCancellation
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ClosedHandleCommonScale

/-! Affine changes of inverse scale preserve the cusp-degree filtration and
commute with the actual scalar factor formulas. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

theorem series_cusp_polynomial_rescale_const (F : ℕ → Series) (K : ℕ) (c : ℝ)
    (hF : SeriesCuspPolynomialThrough F K) :
    SeriesCuspPolynomialThrough (fun n => PowerSeries.rescale c (F n)) K := by
  intro i hi
  obtain ⟨q,hq,he⟩ := hF i hi
  refine ⟨Polynomial.C (c^i)*q,Polynomial.natDegree_mul_le.trans (by
    simpa only [Polynomial.natDegree_C,zero_add] using hq),?_⟩
  intro n
  rw [Polynomial.eval_mul,Polynomial.eval_C,he,PowerSeries.coeff_rescale]

private theorem coeff_inverse_linear (c : ℝ) (i : ℕ) :
    PowerSeries.coeff i (1-C c*PowerSeries.X : Series)⁻¹ = c^i := by
  have h := inverse_linear_pow_coeff c 1 i le_rfl
  simpa only [pow_one,Nat.one_add,Nat.succ_sub_one,Nat.choose_self,Nat.cast_one,one_mul] using h

theorem series_cusp_polynomial_inverse_affine (K : ℕ) (a b : ℝ) :
    SeriesCuspPolynomialThrough
      (fun n => (1-C (a+b*n)*PowerSeries.X : Series)⁻¹) K := by
  intro i _
  let Q : Polynomial ℝ := Polynomial.C a+Polynomial.C b*Polynomial.X
  have hQ : Q.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le
    (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
  refine ⟨Q^i,Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hQ).trans_eq (Nat.mul_one _)),?_⟩
  intro n
  simp only [Polynomial.eval_pow,Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,coeff_inverse_linear]

theorem rescale_inverse_linear_cusp (a c : ℝ) :
    PowerSeries.rescale a (1-C c*PowerSeries.X : Series)⁻¹ =
      (1-C (a*c)*PowerSeries.X : Series)⁻¹ := by
  apply PowerSeries.ext
  intro i
  simp only [PowerSeries.coeff_rescale,coeff_inverse_linear,mul_pow]

private theorem inverse_linear_pow_coeff_total (c : ℝ) (i k : ℕ) :
    PowerSeries.coeff k (((1-C c*PowerSeries.X : Series)⁻¹)^i) =
      (Nat.choose (i+k-1) k:ℝ)*c^k := by
  by_cases hi : 1 ≤ i
  · exact inverse_linear_pow_coeff c i k hi
  · have he : i=0 := by omega
    subst i
    by_cases hk : k=0
    · subst k
      simp
    · have hz : (k-1).choose k=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [pow_zero,PowerSeries.coeff_one,zero_add,ite_eq_right hk,hz,Nat.cast_zero,zero_mul]

theorem rescale_complexityShift_rescale_cusp (a b c : ℝ) (F : Series) :
    PowerSeries.rescale a (complexityShift c (PowerSeries.rescale b F)) =
      complexityShift (a*c) (PowerSeries.rescale (a*b) F) := by
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_rescale,complexityShift_coeff_sum,complexityShift_coeff_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [PowerSeries.coeff_rescale,inverse_linear_pow_coeff_total,mul_pow]
  have he : a^j*a^(i-j)=a^i := by rw [← pow_add,Nat.add_sub_of_le hj']
  rw [← he]
  ring

theorem complexityShift_inv_cusp (c : ℝ) (F : Series) (hF : constantCoeff F ≠ 0) :
    complexityShift c F⁻¹ = (complexityShift c F)⁻¹ :=
  V5.subst_inverse_of_constant_ne_zero F _ (shiftVariable_constant c) hF

theorem complexityShift_add_cusp (c d : ℝ) (F : Series) :
    complexityShift d (complexityShift c F) = complexityShift (c+d) F := by
  let z := shiftVariable d
  let u : Series := 1-C d*PowerSeries.X
  let v : Series := 1-C (c+d)*PowerSeries.X
  let w : Series := 1-C c*z
  have hz : constantCoeff z = 0 := shiftVariable_constant d
  have hu : constantCoeff u ≠ 0 := by simp [u]
  have hv : constantCoeff v ≠ 0 := by simp [v]
  have hw : constantCoeff w ≠ 0 := by simp [w,hz]
  have hzu : z*u=PowerSeries.X := by
    change (PowerSeries.X*u⁻¹)*u=PowerSeries.X
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ hu,mul_one]
  have huv : w*u=v := by
    calc
      _ = u-C c*(z*u) := by unfold w; ring
      _ = _ := by rw [hzu]; unfold u v; simp only [map_add]; ring
  have hEq : (shiftVariable c).subst z = shiftVariable (c+d) := by
    have hSub := PowerSeries.HasSubst.of_constantCoeff_zero' hz
    have hDen : (1-C c*PowerSeries.X : Series).subst z = w := by
      unfold w
      rw [← PowerSeries.coe_substAlgHom hSub,map_sub,map_one,map_mul,
        PowerSeries.substAlgHom_X]
      rw [PowerSeries.coe_substAlgHom hSub,PowerSeries.subst_C] <;> rfl
    change (PowerSeries.X*(1-C c*PowerSeries.X)⁻¹ : Series).subst z = PowerSeries.X*v⁻¹
    rw [PowerSeries.subst_mul hSub,PowerSeries.subst_X hSub,
      V5.subst_inverse_of_constant_ne_zero _ _ hz (by simp),hDen]
    calc
      _ = z*w⁻¹*(v*v⁻¹) := by rw [PowerSeries.mul_inv_cancel _ hv,mul_one]
      _ = (z*u)*(w⁻¹*w)*v⁻¹ := by rw [← huv]; ring
      _ = _ := by rw [hzu,PowerSeries.inv_mul_cancel _ hw,mul_one]
  unfold complexityShift
  rw [PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant c))
    (PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant d)),hEq]

end WP.HigherOrder

namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.HigherOrder PowerSeries

theorem physicalClosedHandleSeries_eq_formalGenus (P : PsiTheory) :
    physicalClosedHandleSeries P = complexityShift 1 (formalGenus P 0 0) := by
  rw [formalGenus_descent P 0 0 (by omega)]
  unfold physicalClosedHandleSeries descendGenus
  simp only [Nat.zero_add,complexityShift_mul,V5.complexityShift_one_neg_one]
  rw [complexityShift_inv_cusp 1 (formalCusp P 0 0) (by simp)]

end WP.V5.Spectral.LeadingPantsVolumeProof
