import Papers.WP.Proof.Spectral.ResidueRank.Factorization
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace WP.V5.Stage1.ResidueRank
open Matrix

/-- A rank-sized Schur block is a genuine algebraic regularizer for the
simple-pole determinant. No invertibility of H is required; r=0 is retained. -/
lemma schur_residue_regularizer (n r : ℕ) (H : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin r) ℂ) (V : Matrix (Fin r) (Fin n) ℂ)
    (t : ℂ) (ht : t≠0) :
    (Matrix.fromBlocks H U (-V) (t • (1 : Matrix (Fin r) (Fin r) ℂ))).det=
      t^r*(H+t⁻¹ • (U*V)).det := by
  let D : Matrix (Fin r) (Fin r) ℂ:=t • 1
  have hdetD : D.det=t^r := by
    dsimp [D]
    rw [Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]
  let _ : Invertible D:=Matrix.invertibleOfIsUnitDet D
    (isUnit_iff_ne_zero.mpr (hdetD.symm ▸ pow_ne_zero r ht))
  have hinvD : ⅟D=t⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    apply invOf_eq_right_inv
    dsimp [D]
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ ht,one_smul]
  change (Matrix.fromBlocks H U (-V) D).det=_
  rw [Matrix.det_fromBlocks₂₂,hdetD,hinvD,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_neg,smul_neg,sub_neg_eq_add]

end WP.V5.Stage1.ResidueRank
