import Papers.WP.Proof.Geometry.BasedDisplacement
import Papers.WP.Proof.Spectral.Hecke.Poincare.ConeWordSize
import Papers.WP.Proof.Spectral.Hecke.Poincare.DigitEnumeration

/-! Uniform comparison between the original hyperbolic Poincaré weights and
the size of the same word expressed in the invariant cone basis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicMargulis

def coneSquareNorm (M : ConeMatrix) : ℝ :=
  (M 0 0)^2 + (M 0 1)^2 + (M 1 0)^2 + (M 1 1)^2

private theorem coneSquareNorm_conjugate (M : ConeMatrix) :
    coneSquareNorm (coneBasisInv * M * coneBasis) = coneSquareNorm M := by
  norm_num [coneSquareNorm,coneBasisInv,coneBasis,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

private theorem coneSquareNorm_smul (a : ℝ) (M : ConeMatrix) :
    coneSquareNorm (a • M) = a^2 * coneSquareNorm M := by
  simp only [coneSquareNorm,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem signProduct_sq (ds : List HeckeDigit) : ((ds.map HeckeDigit.sign).prod)^2 = 1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons,mul_pow,ih,mul_one]
    rcases d with ⟨b,d⟩
    cases b <;> norm_num [HeckeDigit.sign]

theorem coneWord_squareNorm_eq (w : ℝ) (ds : List HeckeDigit) :
    coneSquareNorm (coneWord w ds) = coneSquareNorm (actualDigitWord w ds).val := by
  rw [coneWord_eq,coneSquareNorm_smul,signProduct_sq,one_mul,coneSquareNorm_conjugate]

theorem cosh_matrix_squareNorm (A : SL(2,ℝ)) :
    Real.cosh (dist UpperHalfPlane.I (A • UpperHalfPlane.I)) = coneSquareNorm A.val / 2 := by
  rw [cosh_dist_I_smul]
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  change 1 + 2 * (((A 0 0 - A 1 1) / 2)^2 + ((A 0 1 + A 1 0) / 2)^2) =
    ((A 0 0)^2 + (A 0 1)^2 + (A 1 0)^2 + (A 1 1)^2) / 2
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at hd
  nlinarith only [hd]

theorem cosh_actualDigitWord (w : ℝ) (ds : List HeckeDigit) :
    Real.cosh (dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I)) =
      coneSquareNorm (coneWord w ds) / 2 := by
  rw [coneWord_squareNorm_eq]
  exact cosh_matrix_squareNorm _

private theorem wordSize_square_bounds {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) :
    coneSquareNorm (coneWord w ds) ≤ (wordSize w ds)^2 ∧
      (wordSize w ds)^2 ≤ 4 * coneSquareNorm (coneWord w ds) := by
  have h00 := coneWord_nonneg hw ds 0 0
  have h01 := coneWord_nonneg hw ds 0 1
  have h10 := coneWord_nonneg hw ds 1 0
  have h11 := coneWord_nonneg hw ds 1 1
  simp only [coneSquareNorm,wordSize,coneSize,coneRow]
  constructor
  · nlinarith only [mul_nonneg h00 h01,mul_nonneg h00 h10,mul_nonneg h00 h11,
      mul_nonneg h01 h10,mul_nonneg h01 h11,mul_nonneg h10 h11]
  · nlinarith only [sq_nonneg (coneWord w ds 0 0 - coneWord w ds 0 1),
      sq_nonneg (coneWord w ds 0 0 - coneWord w ds 1 0),
      sq_nonneg (coneWord w ds 0 0 - coneWord w ds 1 1),
      sq_nonneg (coneWord w ds 0 1 - coneWord w ds 1 0),
      sq_nonneg (coneWord w ds 0 1 - coneWord w ds 1 1),
      sq_nonneg (coneWord w ds 1 0 - coneWord w ds 1 1)]

theorem exp_actualDigitWord_bounds {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) :
    (wordSize w ds)^2 / 8 ≤ Real.exp (dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I)) ∧
      Real.exp (dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I)) ≤ (wordSize w ds)^2 := by
  let d := dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I)
  change _ ≤ Real.exp d ∧ Real.exp d ≤ _
  have hd : 0 ≤ d := dist_nonneg
  have h := cosh_actualDigitWord w ds
  change Real.cosh d = _ at h
  rw [Real.cosh_eq] at h
  have hNegLe : Real.exp (-d) ≤ Real.exp d := Real.exp_le_exp.mpr (by linarith)
  have hNeg := Real.exp_pos (-d)
  have hs := wordSize_square_bounds hw ds
  constructor <;> linarith [hs.1,hs.2]

def conePoincareWeight (w s : ℝ) (ds : List HeckeDigit) : ℝ :=
  (wordSize w ds) ^ (-2 * s)

theorem conePoincareWeight_pos {w : ℝ} (hw : 2 ≤ w) (s : ℝ) (ds : List HeckeDigit) :
    0 < conePoincareWeight w s ds := Real.rpow_pos_of_pos (wordSize_pos hw ds) _

theorem actualDigitWord_weight_bounds {w s : ℝ} (hw : 2 ≤ w) (hs : 0 ≤ s) (ds : List HeckeDigit) :
    conePoincareWeight w s ds ≤ Real.exp (-s * dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I)) ∧
      Real.exp (-s * dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I))
        ≤ (8 : ℝ)^s * conePoincareWeight w s ds := by
  let d := dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I)
  have hd : Real.exp (-s*d) = (Real.exp d)^(-s) := by rw [mul_comm,Real.exp_mul]
  change _ ≤ Real.exp (-s*d) ∧ Real.exp (-s*d) ≤ _
  rw [hd]
  have h := exp_actualDigitWord_bounds hw ds
  change _ ≤ Real.exp d ∧ Real.exp d ≤ _ at h
  have hP : 0 < wordSize w ds := wordSize_pos hw ds
  have h₂ : ((wordSize w ds)^2)^(-s) = conePoincareWeight w s ds := by
    unfold conePoincareWeight
    rw [← Real.rpow_natCast_mul hP.le,show ((2 : ℕ) : ℝ)*(-s)=(-2)*s by norm_num]
  constructor
  · rw [← h₂]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h.2 (neg_nonpos.mpr hs)
  · calc
      _ ≤ (((wordSize w ds)^2)/8)^(-s) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (sq_pos_of_pos hP) (by norm_num)) h.1 (neg_nonpos.mpr hs)
      _ = _ := by
        rw [Real.div_rpow (sq_nonneg _) (by norm_num : 0 ≤ (8:ℝ)),h₂,
          Real.rpow_neg (by norm_num : 0 ≤ (8:ℝ)),div_inv_eq_mul,mul_comm]

theorem actual_poincare_iff_cone_summable {w s : ℝ} (hw : 2 ≤ w) (hs : 0 ≤ s) :
    PoincareConverges w s ↔ Summable (conePoincareWeight w s) := by
  rw [hecke_digit_summable_iff hw]
  constructor
  · intro h
    exact h.of_nonneg_of_le
      (fun ds => (conePoincareWeight_pos hw s ds).le)
      (fun ds => (actualDigitWord_weight_bounds hw hs ds).1)
  · intro h
    exact (h.mul_left ((8 : ℝ)^s)).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
      (fun ds => (actualDigitWord_weight_bounds hw hs ds).2)

#print axioms actual_poincare_iff_cone_summable

end WP.V5.Spectral.HeckePoincareProof
