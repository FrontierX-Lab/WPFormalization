import Papers.WP.Proof.Spectral.Funnel.PairNormalization.ParabolicPartnerNormalization

/-! A single genuine determinant-one conjugator normalizes both matrices.
The negative actual product trace, rather than an assigned waist, is input. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ParabolicPairProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open WP.Geometry.HyperbolicModel.Axial.Classification
open scoped MatrixGroups

lemma horizontal_conjugate_A (r a : ℝ) :
    parabolicA r*parabolicA a*(parabolicA r)⁻¹=parabolicA a := by
  rw [parabolicA_inv]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  change !![1,r;0,1]*!![1,a;0,1]*!![1,-r;0,1]=!![1,a;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

lemma dilation_conjugate_A (r : ℝ) (hr : r ≠ 0) (a : ℝ) :
    diagonalPair r r⁻¹ (mul_inv_cancel₀ hr)*parabolicA a*
      (diagonalPair r r⁻¹ (mul_inv_cancel₀ hr))⁻¹=parabolicA (r^2*a) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  unfold diagonalPair parabolicA
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  all_goals field_simp

lemma dilation_conjugate_B (r : ℝ) (hr : r ≠ 0) (b : ℝ) :
    diagonalPair r r⁻¹ (mul_inv_cancel₀ hr)*parabolicB b*
      (diagonalPair r r⁻¹ (mul_inv_cancel₀ hr))⁻¹=parabolicB (b/r^2) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  unfold diagonalPair parabolicB
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  all_goals field_simp

/-- Exact actual pair normal form, with the same simultaneous conjugator
and the actual source w. This does NOT assert an arbitrary weak native model
has the required physical peripheral marking or trace dictionary. -/
theorem normalize_two_parabolics (a w : ℝ) (ha : 0 < a) (hw : 0 < w)
    (Y : SL(2,ℝ)) (htr : Matrix.trace Y.val=2)
    (hprod : Matrix.trace (parabolicA a*Y).val=2-w^2) :
    ∃ C : SL(2,ℝ), C*parabolicA a*C⁻¹=parabolicA w ∧ C*Y*C⁻¹=parabolicB w := by
  have hac : a*Y 1 0= -w^2 := by
    rw [trace_A_partner,htr] at hprod
    linarith
  have hc : Y 1 0 ≠ 0 := by
    intro hc
    rw [hc,mul_zero] at hac
    nlinarith [sq_pos_of_pos hw]
  let r:=Real.sqrt (w/a)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hw ha)
  have hr2 : r^2=w/a := Real.sq_sqrt (le_of_lt (div_pos hw ha))
  let D:=diagonalPair r r⁻¹ (mul_inv_cancel₀ (ne_of_gt hr))
  let H:=parabolicA ((1-Y 0 0)/Y 1 0)
  refine ⟨D*H,?_,?_⟩
  · calc
      (D*H)*parabolicA a*(D*H)⁻¹=D*(H*parabolicA a*H⁻¹)*D⁻¹ := by group
      _=D*parabolicA a*D⁻¹ := by rw [horizontal_conjugate_A]
      _=parabolicA (r^2*a) := dilation_conjugate_A r (ne_of_gt hr) a
      _=parabolicA w := by rw [hr2,div_mul_cancel₀ _ (ne_of_gt ha)]
  · calc
      (D*H)*Y*(D*H)⁻¹=D*(H*Y*H⁻¹)*D⁻¹ := by group
      _=D*parabolicB (-(Y 1 0))*D⁻¹ := by rw [normalize_parabolic_partner Y htr hc]
      _=parabolicB (-(Y 1 0)/r^2) := dilation_conjugate_B r (ne_of_gt hr) _
      _=parabolicB w := by
        congr 1
        rw [hr2]
        field_simp
        nlinarith

end WP.V5.Spectral.ParabolicPairProof
