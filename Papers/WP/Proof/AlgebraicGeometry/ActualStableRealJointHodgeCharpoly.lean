import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Newton's first three identities in the characteristic polynomial of a rank-four matrix. -/

noncomputable section
set_option autoImplicit false

open Matrix Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.RankFour

variable {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)

set_option maxHeartbeats 1300000 in
-- Expand four three-by-three minors and the three low traces in a common polynomial ring.
private theorem expansion (t : R) :
    6 * (scalar (Fin 4) t - A).det =
      6 * t^4 - 6 * A.trace * t^3 + 3 * (A.trace^2 - (A^2).trace) * t^2 -
      (A.trace^3 - 3 * A.trace * (A^2).trace + 2 * (A^3).trace) * t + 6 * A.det := by
  rw [det_succ_row_zero,det_succ_row_zero A]
  simp only [Fin.sum_univ_four,det_fin_three,submatrix_apply,Matrix.sub_apply,scalar_apply,
    diagonal_apply,Matrix.trace,Matrix.diag_apply,pow_succ A,pow_zero,one_mul,Matrix.mul_apply]
  norm_num [Fin.succAbove]
  ring

theorem polynomial :
    6 * A.charpoly = C 6 * X^4 - C (6 * A.trace) * X^3 +
      C (3 * (A.trace^2 - (A^2).trace)) * X^2 -
      C (A.trace^3 - 3 * A.trace * (A^2).trace + 2 * (A^3).trace) * X + C (6 * A.det) := by
  simp only [charpoly,charmatrix,map_mul,map_add,map_sub,map_ofNat,map_pow,AddMonoidHom.map_trace,
    RingHom.map_det,← RingHom.mapMatrix_apply]
  simpa only [map_pow] using expansion (C.mapMatrix A) X

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.RankFour
