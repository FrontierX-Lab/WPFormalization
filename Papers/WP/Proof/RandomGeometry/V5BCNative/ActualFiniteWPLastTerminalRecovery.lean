import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPeriod
import Papers.WP.Proof.Geometry.HyperbolicClassification
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! In the exact root gauge the omitted terminal fold is recovered by a
linear trace equation for the actual lower-unipotent origin generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups ContDiff
open Matrix
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry

/-- Follow the actual rightmost leaf in the fixed finite shape. -/
def actualFiniteShapeLastTerminal : Shape → List Bool
  | .nil => []
  | .node _ _ r => true :: actualFiniteShapeLastTerminal r

/-- The original ordered terminal product with its last leaf omitted. -/
def actualFiniteShapeTerminalPrefix : Shape → List Bool → FreeGroup (Option (List Bool))
  | .nil, _ => 1
  | .node _ l r, p =>
    actualFiniteOrderedLeafWord l (p ++ [false]) * actualFiniteShapeTerminalPrefix r (p ++ [true])

theorem actual_finite_ordered_leaf_word_last (s : Shape) (p : List Bool) :
    actualFiniteOrderedLeafWord s p =
      actualFiniteShapeTerminalPrefix s p *
        FreeGroup.of (some (p ++ actualFiniteShapeLastTerminal s)) := by
  induction s generalizing p with
  | nil =>
    simp [actualFiniteOrderedLeafWord,actualFiniteShapeTerminalPrefix,actualFiniteShapeLastTerminal]
  | node a l r _ ih =>
    simp only [actualFiniteOrderedLeafWord,actualFiniteShapeTerminalPrefix,
      actualFiniteShapeLastTerminal,ih,List.append_assoc,List.singleton_append,mul_assoc]

/-- An actual lower unipotent in the root gauge, with its original pole at zero. -/
def actualFiniteWPLowerUnipotent (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1,0;t,1],by norm_num [Matrix.det_fin_two]⟩

local notation "Lower" => actualFiniteWPLowerUnipotent
local notation "RootFold" => leafTranslationSL

private theorem lower_add (a b : ℝ) : Lower (a+b) = Lower a * Lower b := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualFiniteWPLowerUnipotent,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_mul]

/-- Conjugating the actual upper translation into a frame at pole zero
gives the genuine lower translation with its literal squared scaling. -/
theorem actual_finite_wp_lower_unipotent_conjugation (Q : SL(2, ℝ)) (r : ℝ)
    (hQ : Q 0 0 = 0) :
    Q * unipotent r * Q⁻¹ = Lower (-r * Q 1 0 ^ 2) := by
  have hDet := Q.det_coe
  rw [Matrix.det_fin_two,hQ,zero_mul,zero_sub] at hDet
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualFiniteWPLowerUnipotent,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two,hQ]
  all_goals first | exact hDet | simpa only [mul_comm] using hDet | ring

/-- Recover the omitted terminal matrix from the original ordered prefix
and the actual origin width. -/
def actualFiniteWPLastTerminalMatrix (P : SL(2, ℝ)) (t : ℝ) : SL(2, ℝ) :=
  P⁻¹ * Lower t * RootFold⁻¹

local notation "Last" => actualFiniteWPLastTerminalMatrix

/-- The original terminal trace uses the coefficient of the genuine origin width. -/
def actualFiniteWPLastTerminalTraceSlope (P : SL(2, ℝ)) : ℝ :=
  Matrix.trace (Last P 1).val - Matrix.trace (Last P 0).val

local notation "Slope" => actualFiniteWPLastTerminalTraceSlope

theorem actual_finite_wp_last_terminal_trace_affine (P : SL(2, ℝ)) (t : ℝ) :
    Matrix.trace (Last P t).val = Matrix.trace (Last P 0).val + Slope P * t := by
  simp only [actualFiniteWPLastTerminalMatrix,actualFiniteWPLastTerminalTraceSlope,
    Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two,actualFiniteWPLowerUnipotent]
  simp
  ring

/-- The recovered width is exact for every nonzero actual trace coefficient. -/
theorem actual_finite_wp_last_terminal_width_unique (P : SL(2, ℝ)) (t c : ℝ)
    (hS : Slope P ≠ 0) (h : Matrix.trace (Last P t).val = c) :
    t = (c - Matrix.trace (Last P 0).val) / Slope P := by
  rw [actual_finite_wp_last_terminal_trace_affine] at h
  apply (eq_div_iff hS).mpr
  linarith only [h,mul_comm t (Slope P)]

private theorem lower_shift_leaf (P : SL(2, ℝ)) (t : ℝ) :
    Last P (t+1) = Last P t * (RootFold * Lower 1 * RootFold⁻¹) := by
  rw [actualFiniteWPLastTerminalMatrix,actualFiniteWPLastTerminalMatrix,lower_add]
  group

/-- The trace coefficient vanishes exactly when the omitted terminal fixes
the literal other root-origin endpoint, in its original unit root gauge. -/
theorem actual_finite_wp_last_terminal_slope_at_actual_word (P C : SL(2, ℝ)) (t : ℝ)
    (h : P * C * RootFold = Lower t) :
    Slope P = C 0 0 + C 0 1 - (C 1 0 + C 1 1) := by
  have hC : Last P t = C := by
    rw [actualFiniteWPLastTerminalMatrix,←h]
    group
  have hT : Matrix.trace (Last P (t+1)).val - Matrix.trace (Last P t).val = Slope P := by
    rw [actual_finite_wp_last_terminal_trace_affine P (t+1),
      actual_finite_wp_last_terminal_trace_affine P t]
    ring
  rw [←hT,lower_shift_leaf,hC]
  have hMatrix : (RootFold * Lower 1 * RootFold⁻¹).val = !![(2 : ℝ),-1;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leafTranslationSL,actualFiniteWPLowerUnipotent,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  simp only [Matrix.SpecialLinearGroup.coe_mul,hMatrix,Matrix.trace_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two]
  norm_num
  ring

/-- Global real coordinates for a positive parabolic terminal with a finite pole.
The second coordinate stores the logarithm of the negative lower-left entry. -/
def actualFiniteWPTerminalMatrix (z : ℝ × ℝ) : SL(2, ℝ) :=
  let c := -Real.exp z.2
  ⟨!![1 + z.1*c,-z.1^2*c;c,1 - z.1*c],by
    rw [Matrix.det_fin_two]
    change (1 + z.1*c) * (1 - z.1*c) - (-z.1^2*c)*c = 1
    ring⟩

/-- Read the exact real pole and logarithmic scale of the positive parabolic. -/
def actualFiniteWPTerminalCoordinates (C : SL(2, ℝ)) : ℝ × ℝ :=
  ((C 0 0 - 1) / C 1 0, Real.log (-(C 1 0)))

theorem actual_finite_wp_terminal_matrix_coordinates (C : SL(2, ℝ))
    (hTr : Matrix.trace C.val = 2) (hc : C 1 0 < 0) :
    actualFiniteWPTerminalMatrix (actualFiniteWPTerminalCoordinates C) = C := by
  let c := C 1 0
  let a := C 0 0-1
  have hc' : c ≠ 0 := hc.ne
  have hd : C 1 1 = 1-a := by
    rw [Matrix.trace_fin_two] at hTr
    dsimp [a]
    linarith only [hTr]
  have hb : C 0 1 = -(a^2)/c := by
    apply (eq_div_iff hc').mpr
    have h := C.det_coe
    rw [Matrix.det_fin_two,hd] at h
    dsimp [a,c] at h ⊢
    linarith only [show C 0 0 * (1-(C 0 0-1)) - C 0 1 * C 1 0 = 1 from h]
  have hExtract : -Real.exp (Real.log (-c)) = c := by rw [Real.exp_log (neg_pos.mpr hc),neg_neg]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · change 1 + (a/c)*(-Real.exp (Real.log (-c))) = _
    rw [hExtract,div_mul_cancel₀ _ hc']
    dsimp [a]
    ring
  · change -(a/c)^2*(-Real.exp (Real.log (-c))) = C 0 1
    rw [hExtract,hb]
    field_simp
  · exact hExtract
  · change 1 - (a/c)*(-Real.exp (Real.log (-c))) = C 1 1
    rw [hExtract,div_mul_cancel₀ _ hc',hd]

theorem contDiff_actual_finite_wp_terminal_matrix (i j : Fin 2) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => actualFiniteWPTerminalMatrix z i j) := by
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => 1 + z.1 * (-Real.exp z.2))
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => -z.1^2 * (-Real.exp z.2))
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => -Real.exp z.2)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => 1 - z.1 * (-Real.exp z.2))
    fun_prop

/-- Positive trace is recovered with the same literal SL sign of the original
oriented marked relation. -/
def actualFiniteWPRecoverLastTerminal (P : SL(2, ℝ)) (positive : Bool) : SL(2, ℝ) :=
  let c : ℝ := if positive then 2 else -2
  let C := Last P ((c - Matrix.trace (Last P 0).val) / Slope P)
  if positive then C else -C

theorem actual_finite_wp_recover_last_terminal_eq (P C : SL(2, ℝ))
    (positive : Bool) (t : ℝ) (hS : Slope P ≠ 0) (hTr : Matrix.trace C.val = 2)
    (hWord : P * (if positive then C else -C) * RootFold = Lower t) :
    actualFiniteWPRecoverLastTerminal P positive = C := by
  have hC : Last P t = if positive then C else -C := by
    rw [actualFiniteWPLastTerminalMatrix,←hWord]
    group
  have hTrace : Matrix.trace (Last P t).val = if positive then 2 else -2 := by
    rw [hC]
    cases positive
    · simpa only [Bool.false_eq_true,ite_false,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg]
        using congrArg Neg.neg hTr
    · exact hTr
  have hT := actual_finite_wp_last_terminal_width_unique _ _ _ hS hTrace
  dsimp only [actualFiniteWPRecoverLastTerminal]
  rw [←hT,hC]
  cases positive <;> simp

end WP.V5.Brownian.BC.FiniteForestGeometry
