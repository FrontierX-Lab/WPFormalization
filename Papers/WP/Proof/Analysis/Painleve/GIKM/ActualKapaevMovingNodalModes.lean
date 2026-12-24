import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMovingNodalRates

/-! The exact diagonal and off-diagonal rates in the two original nodal modes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- The two ordered eigencolumns on the original shifted root sheet. -/
def nodalModeFrame (r : ℂ) : Mat2 := !![r, -r; 1, 1]

/-- The literal inverse on each nonzero shifted root sheet. -/
def nodalModeFrameInv (r : ℂ) : Mat2 := !![(2 * r)⁻¹, 1 / 2; -(2 * r)⁻¹, 1 / 2]

theorem nodalModeFrameInv_mul_frame {r : ℂ} (hr : r ≠ 0) : nodalModeFrameInv r * nodalModeFrame r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nodalModeFrameInv, nodalModeFrame, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;> field_simp [hr] <;> ring

/-- The dominant part of the original coupled equation is diagonal in the actual modes. -/
theorem movingNodalLeadingCoefficient_to_modes {p r : ℂ} (h : r ^ 2 = p + 2) (hr : r ≠ 0) :
    let G := (4 / 5 : ℂ) * r ^ 5 - 4 * r ^ 3
    nodalModeFrameInv r * movingNodalLeadingCoefficient p * nodalModeFrame r = !![G, 0; 0, -G] := by
  have hp : p = r ^ 2 - 2 := eq_sub_of_add_eq h.symm
  subst p
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nodalModeFrame, nodalModeFrameInv, movingNodalLeadingCoefficient,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hr] <;> ring

/-- In the eigenbasis, the original larger error is off-diagonal. -/
theorem actualMovingNodal_error_modes (p : ℂ) {r b : ℂ} (hr : r ≠ 0) (hb : b ≠ 0) :
    let E := (10 * b ^ 9)⁻¹ • actualMovingNodalCoefficient 0 p b - movingNodalLeadingCoefficient p
    let e := actualNodalScalarError b
    let d := actualNodalDiagonalError p b
    let A := (8 * p ^ 2 + 8 * p * (e + 2) - 96) / (20 * r)
    let B := -(8 * p * r / 20)
    nodalModeFrameInv r * E * nodalModeFrame r =
      !![(A + B) * e, d + (A - B) * e; d - (A - B) * e, -(A + B) * e] := by
  dsimp only
  rw [actualMovingNodal_normalized_error_entries p hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nodalModeFrame, nodalModeFrameInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hr] <;> ring

end WP.Analysis.PainleveKapaevSaddleActual
