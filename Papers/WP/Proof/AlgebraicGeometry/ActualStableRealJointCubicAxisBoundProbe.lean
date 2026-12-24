import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundSeries
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeDiagonal

/-! Read a residual background coefficient after holding an arbitrary list fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

open WP.Analysis.DifferentialPolynomials Slope Polynomial
local notation "P" => topologicalPsiTheory
variable {g m : ℕ}

def entry (g : ℕ) (p : List ℕ) (l : Fin m → ℕ) : Double :=
  C (C (signed P g (p ++ backgroundDegrees l))) * ∏ i, atomPoly i.val (l i)

theorem cancel (hg : 3 ≤ g) (H : Tests g) (p : List ℕ) (ha : p.length ≤ (g - 1) / 2)
    (hs : m + p.sum = 3 * g - 3 + p.length) :
    ∑ l ∈ backgrounds m, entry g p l = 0 := by
  apply eval_injective
  rw [map_zero]
  have h := series_zero_of_tests hg H p m ((active_le p).trans ha) hs
  suffices evalXY (∑ l ∈ backgrounds m, entry g p l) = PowerSeries.X ^ m * series P g p m by
    rw [this,h,mul_zero]
  rw [map_sum,series,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [mul_left_comm,weight_scaled hl,entry,map_mul,evalXY_C_C,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [atomPoly,map_mul,evalXY_C_C,map_pow,eval_kernel,scaledAtom,mul_comm]

def readout (g : ℕ) (p : List ℕ) (n r : ℕ) (l : Fin m → ℕ) :=
  ((ray (entry g p l)).coeff n).coeff r

theorem readout_exact (p : List ℕ) (n r : ℕ) (l : Fin m → ℕ) (hn : n ≤ (degrees l).length) :
    readout g p n r l =
      if (degrees l).length = n ∧ Slope.excess (degrees l) = r then
        defect P g (p.map Int.ofNat ++ degrees l) * symmetryFactor l *
          magnitude (backgroundDegrees l)
      else 0 := by
  have he : entry g p l = C (C (signed P g (p ++ backgroundDegrees l) *
      symmetryFactor l)) * symbols (backgroundDegrees l) := by
    simp only [symmetryFactor,map_mul,map_prod]
    simp [entry,atomPoly,Finset.prod_mul_distrib,symbols,backgroundDegrees,
      List.flatMap_def,List.map_flatten,List.prod_flatten,List.finRange,List.prod_ofFn,mul_assoc]
  obtain ⟨q,hq,hq'⟩ := ray_symbols (backgroundDegrees l)
  rw [readout,he,map_mul,ray_const,hq,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow']
  have hl : (degrees l).length = (backgroundDegrees l).length := List.length_map _
  rw [hl] at hn ⊢
  rcases hn.eq_or_lt with rfl|h
  · rw [ite_eq_left (by rfl),tsub_self,hq',coeff_C_mul_X_pow,
      show (backgroundDegrees l).map Int.ofNat = degrees l from rfl,signed,List.map_append]
    by_cases he : Slope.excess (degrees l) = r
    · rw [ite_eq_left he.symm,ite_eq_left ⟨rfl,he⟩]
      rfl
    rw [ite_eq_right (Ne.symm he),ite_eq_right (fun ht => he ht.2),mul_zero]
  rw [ite_eq_right (not_le.mpr h),coeff_zero,mul_zero,
    ite_eq_right (fun ht => h.ne' ht.1)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
