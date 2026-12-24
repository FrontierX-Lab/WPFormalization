import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeWeight

/-! The coefficient of the first transverse derivative for a list with a single large exponent. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal PowerSeries

local notation "t" => PowerSeries.X

theorem twos (k : ℕ) : evalXY (symbols (List.replicate k 2)) =
    (t : PowerSeries ℝ)^k * (Bessel.b 0)^k := by
  simp [symbols,eval_kernel,scaled,mul_pow]

theorem twos_diff (k : ℕ) :
    (t : PowerSeries ℝ) ^ (k-1) ∣ diff (symbols (List.replicate k 2)) := by
  have h : weight (List.replicate k 2) = k := by simp [weight]
  simpa only [h] using derivative_order (List.replicate k 2) 1 (by simp)

theorem read (i k : ℕ) (hi : 3 ≤ i) :
    PowerSeries.coeff k (diff (symbols (i :: List.replicate k 2))) = amplitude (i-2) := by
  have h : (t : PowerSeries ℝ) ^ (k+1) ∣
      evalXY (kernel (i-2)) * diff (symbols (List.replicate k 2)) := by
    apply dvd_trans (pow_dvd_pow _ (show k + 1 ≤ (i - 1) + (k - 1) by omega))
    rw [pow_add]
    exact mul_dvd_mul (direct i (by omega)) (twos_diff k)
  rw [symbols_cons,diff_mul,map_add,X_pow_dvd_iff.mp h k (by omega),add_zero,
    twos,mul_left_comm,coeff_X_pow_mul',ite_eq_left (by omega),tsub_self,
    coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,diff_kernel,Bessel.b_zero]
  norm_num [WP.External.TopPairing.insertionCoeff]

variable {m : ℕ}

theorem split_symbol (P : PsiTheory) (g : ℕ) (l : Fin m → ℕ) :
    term P g l = Polynomial.C (Polynomial.C
      (signed P g (backgroundDegrees l) * symmetryFactor l)) * symbols (backgroundDegrees l) := by
  simp only [symmetryFactor,map_mul,map_prod]
  simp [term,atomPoly,Finset.prod_mul_distrib,symbols,backgroundDegrees,
    List.flatMap_def,List.map_flatten,List.prod_flatten,List.finRange,List.prod_ofFn,mul_assoc]

theorem diff_term (P : PsiTheory) (g : ℕ) (l : Fin m → ℕ) (k : ℕ) :
    PowerSeries.coeff k (diff (term P g l)) = signed P g (backgroundDegrees l) * symmetryFactor l *
      PowerSeries.coeff k (diff (symbols (backgroundDegrees l))) := by
  rw [split_symbol,diff_mul,evalXY_C_C,show ∀ r : ℝ,
    diff (Polynomial.C (Polynomial.C r)) = 0 from fun r => by simp [diff]]
  rw [zero_mul,zero_add,PowerSeries.coeff_C_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
