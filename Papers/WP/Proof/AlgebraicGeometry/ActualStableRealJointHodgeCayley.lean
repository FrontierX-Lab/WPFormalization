import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCharpoly

/-! Cayley–Hamilton applied to the square, with integral Newton coefficients. -/

noncomputable section
set_option autoImplicit false

open Matrix Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.RankFour

variable {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)

private theorem recurrence (B : Matrix (Fin 4) (Fin 4) R) :
    6 * (A^4 * B).trace - (6 * A.trace) * (A^3 * B).trace +
      (3 * (A.trace^2 - (A^2).trace)) * (A^2 * B).trace -
      (A.trace^3 - 3 * A.trace * (A^2).trace + 2 * (A^3).trace) * (A * B).trace +
      (6 * A.det) * B.trace = 0 := by
  have h := congrArg (aeval A) (polynomial A).symm
  simp only [map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,aeval_self_charpoly,mul_zero] at h
  have e := congrArg (fun M => (M * B).trace) h
  simp only [add_mul,sub_mul,zero_mul,← map_pow,← Algebra.smul_def,smul_mul_assoc,
    trace_add,trace_sub,trace_smul,trace_zero,smul_eq_mul] at e
  linear_combination e

theorem determinant :
    24 * A.det = A.trace^4 - 6 * A.trace^2 * (A^2).trace +
      3 * (A^2).trace^2 + 8 * A.trace * (A^3).trace - 6 * (A^4).trace := by
  have h := recurrence A 1
  simp only [mul_one,trace_one,Fintype.card_fin,Nat.cast_ofNat] at h
  linear_combination h

theorem trace_nine :
    24 * (A^9).trace =
      24 * (A^2).trace * (A^7).trace -
      12 * ((A^2).trace^2 - (A^4).trace) * (A^5).trace +
      4 * ((A^2).trace^3 - 3 * (A^2).trace * (A^4).trace + 2 * (A^6).trace) * (A^3).trace -
      ((A^2).trace^4 - 6 * (A^2).trace^2 * (A^4).trace + 3 * (A^4).trace^2 +
        8 * (A^2).trace * (A^6).trace - 6 * (A^8).trace) * A.trace := by
  have h := recurrence (A^2) A
  have hd := determinant (A^2)
  simp only [← pow_mul,← pow_succ] at h hd
  norm_num at h hd
  linear_combination 4 * h - A.trace * hd

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.RankFour
