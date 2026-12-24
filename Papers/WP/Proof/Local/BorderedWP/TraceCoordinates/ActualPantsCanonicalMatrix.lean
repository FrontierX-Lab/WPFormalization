import Papers.WP.Proof.Geometry.HyperbolicClassification
import Papers.WP.Proof.Local.AnnularJointBorel.GroupFamily

/-! The character gives continuous literal normalized trinion matrices
after fixing one nonzero signed upper entry. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Matrix

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (diagonal_val)
open WP.V5.RootedHolonomy.PositiveFrame

/-- The three positive absolute signed character traces. -/
def originalPantsLengthTrace (L : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  2 * Real.cosh (L i / 2)

theorem original_pants_length_trace_ge_two (L : Fin 3 → ℝ) (i : Fin 3) :
    2 ≤ originalPantsLengthTrace L i := by
  unfold originalPantsLengthTrace
  linarith [Real.one_le_cosh (L i / 2)]

private theorem original_pants_anchor_trace_gt_two (L : Fin 3 → ℝ) :
    2 < originalPantsLengthTrace L 0 * originalPantsLengthTrace L 1 +
      originalPantsLengthTrace L 2 := by
  have hx := original_pants_length_trace_ge_two L 0
  have hy := original_pants_length_trace_ge_two L 1
  have hz := original_pants_length_trace_ge_two L 2
  nlinarith only [hx,hy,hz,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- True physical translation length of the fixed axial anchor word. -/
def originalPantsAnchorLength (L : Fin 3 → ℝ) : ℝ :=
  2 * Real.arcosh ((originalPantsLengthTrace L 0 * originalPantsLengthTrace L 1 +
    originalPantsLengthTrace L 2) / 2)

theorem original_pants_anchor_length_pos (L : Fin 3 → ℝ) : 0 < originalPantsAnchorLength L := by
  apply mul_pos (by norm_num)
  apply Real.arcosh_pos
  linarith [original_pants_anchor_trace_gt_two L]

private def leadingDiagonal (L : Fin 3 → ℝ) : ℝ :=
  let s := originalPantsAnchorLength L / 2
  (originalPantsLengthTrace L 0 - Real.exp (-s)*originalPantsLengthTrace L 1) /
    (Real.exp s - Real.exp (-s))

private def trailingDiagonal (L : Fin 3 → ℝ) : ℝ :=
  let s := originalPantsAnchorLength L / 2
  (Real.exp s * originalPantsLengthTrace L 1 - originalPantsLengthTrace L 0) /
    (Real.exp s - Real.exp (-s))

private theorem canonical_matrix_divisor_ne_zero (L : Fin 3 → ℝ) :
    let s := originalPantsAnchorLength L / 2
    Real.exp s - Real.exp (-s) ≠ 0 := by
  dsimp
  apply sub_ne_zero.mpr (ne_of_gt _)
  exact Real.exp_lt_exp.mpr (by linarith [original_pants_anchor_length_pos L])

/-- The determinant-one partner matrix with its fixed signed upper entry. -/
def originalPantsCanonicalPartner (L : Fin 3 → ℝ) (e : ℝ) (he : e ≠ 0) : SL(2, ℝ) :=
  ⟨!![leadingDiagonal L, e;
      (leadingDiagonal L * trailingDiagonal L - 1) / e, trailingDiagonal L],by
    rw [Matrix.det_fin_two]
    change leadingDiagonal L * trailingDiagonal L -
      e * ((leadingDiagonal L * trailingDiagonal L - 1) / e) = 1
    field_simp
    ring⟩

theorem continuous_originalPantsAnchorLength : Continuous originalPantsAnchorLength := by
  let f (L : Fin 3 → ℝ) :=
    (originalPantsLengthTrace L 0 * originalPantsLengthTrace L 1 + originalPantsLengthTrace L 2) / 2
  have hf : Continuous f := by unfold f originalPantsLengthTrace; fun_prop
  exact continuous_const.mul (Real.continuousOn_arcosh.comp_continuous hf
    (fun L => show 1 ≤ f L from by dsimp [f]; linarith [original_pants_anchor_trace_gt_two L]))

theorem continuous_originalPantsCanonicalPartner (e : ℝ) (he : e ≠ 0) :
    Continuous (fun L => originalPantsCanonicalPartner L e he) := by
  have hS := continuous_originalPantsAnchorLength.div_const 2
  have hExp : Continuous (fun L => Real.exp (originalPantsAnchorLength L / 2)) :=
    Real.continuous_exp.comp hS
  have hExp' : Continuous (fun L => Real.exp (-(originalPantsAnchorLength L / 2))) :=
    Real.continuous_exp.comp hS.neg
  have hTrace (i : Fin 3) : Continuous (fun L => originalPantsLengthTrace L i) := by
    unfold originalPantsLengthTrace
    fun_prop
  have hLeading : Continuous leadingDiagonal :=
    ((hTrace 0).sub (hExp'.mul (hTrace 1))).div (hExp.sub hExp') canonical_matrix_divisor_ne_zero
  have hTrailing : Continuous trailingDiagonal :=
    ((hExp.mul (hTrace 1)).sub (hTrace 0)).div (hExp.sub hExp') canonical_matrix_divisor_ne_zero
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact hLeading
  · exact continuous_const
  · exact ((hLeading.mul hTrailing).sub continuous_const).div_const _
  · exact hTrailing

theorem original_pants_canonical_partner_character
    (L : Fin 3 → ℝ) (e : ℝ) (he : e ≠ 0) :
    let B := originalPantsCanonicalPartner L e he
    B 0 1 = e ∧ Matrix.trace B.val = originalPantsLengthTrace L 1 ∧
      Matrix.trace (diagonal (originalPantsAnchorLength L) * B).val =
        originalPantsLengthTrace L 0 := by
  let p := originalPantsAnchorLength L
  let a := Real.exp (p / 2)
  let b := Real.exp (-(p / 2))
  let x := originalPantsLengthTrace L 0
  let y := originalPantsLengthTrace L 1
  let B := originalPantsCanonicalPartner L e he
  have hDen : a-b ≠ 0 := canonical_matrix_divisor_ne_zero L
  have h₀ : B 0 0 = (x-b*y)/(a-b) := rfl
  have h₁ : B 1 1 = (a*y-x)/(a-b) := rfl
  have hA : (diagonal p).val 0 0 = a := by simp [a,diagonal_val]
  have hD : (diagonal p).val 1 1 = b := by simp [b,diagonal_val,Real.exp_neg]
  refine ⟨rfl,?_ ,?_⟩
  · change Matrix.trace B.val = y
    rw [Matrix.trace_fin_two]
    change B 0 0 + B 1 1 = y
    rw [h₀,h₁]
    field_simp
    ring
  · change Matrix.trace ((diagonal p).val * B.val) = x
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    have hNE : (diagonal p).val 0 1 = 0 ∧ (diagonal p).val 1 0 = 0 := by simp [diagonal_val]
    simp only [hA,hD,hNE.1,hNE.2,zero_mul,add_zero,zero_add]
    change a * B 0 0 + b * B 1 1 = x
    rw [h₀,h₁]
    field_simp
    ring

end WP.V5.Local.BorderedWP.TraceCoordinates
