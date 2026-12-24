import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedPullActual

/-! Factorial-normalized difference of the actual and pulled-back logarithmic powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Forget.Descent WP.External.TopPairing
open Collision (prepend lower stable_succ string_algebra dilaton_algebra)


theorem mixedPull_coefficient (m i : ℕ) (hi : i < m) (v : ℝ) :
    ((-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) * v) / m.factorial =
      -(insertionCoeff i * (v / (m - (i + 1)).factorial)) := by
  have hf : (m.choose (i + 1) : ℝ) / m.factorial =
      (1 : ℝ) / (i + 1).factorial * (1 / (m - (i + 1)).factorial) := by
    simpa only [one_pow,← mul_div_assoc,mul_one] using exponential_weight_split 1 m (i + 1) hi
  rw [show ((-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) * v) / m.factorial =
      (-1 : ℝ) ^ (i + 1) * v * ((m.choose (i + 1) : ℝ) / m.factorial) by ring,
      hf,insertionCoeff,pow_succ (-1 : ℝ) (i + 1)]
  ring

theorem mixedPull_expand {A : Type} [CommRing A] [Algebra ℝ A]
    (I : A →ₗ[ℝ] ℝ) (x y b : A) (m p : ℕ) :
    I ((x - y) ^ m * (y ^ p * b)) =
      ∑ i : Fin (m + 1), (-1 : ℝ) ^ i.val * (m.choose i.val : ℝ) *
        I (x ^ (m - i.val) * (y ^ (i.val + p) * b)) := by
  rw [sub_eq_add_neg,add_comm x,add_pow,Finset.sum_mul,map_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h : (-y) ^ i.val * x ^ (m - i.val) * (m.choose i.val : A) * (y ^ p * b) =
      (m.choose i.val) •
        ((-1 : ℝ) ^ i.val • (x ^ (m - i.val) * (y ^ (i.val + p) * b))) := by
    rw [nsmul_eq_mul,Algebra.smul_def,map_pow,map_neg,map_one,pow_add,
      ← neg_one_mul y,mul_pow]
    ring
  rw [h,map_nsmul,map_smul,nsmul_eq_mul,smul_eq_mul]
  ring

theorem mixedPull_difference {A : Type} [CommRing A] [Algebra ℝ A]
    (I : A →ₗ[ℝ] ℝ) (x y b : A) (m p : ℕ) :
    I (x ^ m * (y ^ p * b)) / m.factorial =
      I ((x - y) ^ m * (y ^ p * b)) / m.factorial +
        ∑ i : Fin m, insertionCoeff i.val *
          (I (x ^ (m - (i.val + 1)) * (y ^ (i.val + 1 + p) * b)) /
            (m - (i.val + 1)).factorial) := by
  rw [mixedPull_expand,Fin.sum_univ_succ,add_div,Finset.sum_div]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,Nat.choose_zero_right,Nat.cast_one,
    Nat.sub_zero,zero_add,one_mul,mixedPull_coefficient m _ (Fin.isLt _),Finset.sum_neg_distrib,
    neg_add_cancel_right]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
