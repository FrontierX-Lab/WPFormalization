import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.MarkedTraceAssembly
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.NormalizedFrickePair
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! The signed peripheral character supplies a fixed axial anchor on every
original pants face, including the face with three cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicModel.Axial.Uniqueness

private theorem peripheral_trace_mul_inverse (A B : SL(2, ℝ)) :
    Matrix.trace (A * B).val + Matrix.trace (A * B⁻¹).val =
      Matrix.trace A.val * Matrix.trace B.val := by
  change Matrix.trace (A.val * B.val) + Matrix.trace (A.val * Matrix.adjugate B.val) = _
  simp [Matrix.trace_fin_two,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- The same original word `b 0 * (b 1)⁻¹` is axial on each pants face.
It and `b 1` have character fixed by the three physical boundary lengths. -/
theorem actual_pants_signed_character_axial_anchor
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (L : Fin 3 → ℝ)
    (ρ : MarkedRepresentation P L) (b : Fin 3 → Deck R.val)
    (hProd : b 0 * b 1 * b 2 = 1)
    (hLabel : ∀ j, ∃ d : Deck R.val,
      b j = d * P.generator j * d⁻¹ ∨ b j = d * (P.generator j)⁻¹ * d⁻¹)
    (hNon : ¬ Commute (b 0) (b 1)) :
    let a := b 0 * (b 1)⁻¹
    let x := 2 * Real.cosh (L 0 / 2)
    let y := 2 * Real.cosh (L 1 / 2)
    let z := 2 * Real.cosh (L 2 / 2)
    ∃ A B : SL(2, ℝ), (A : PSL2) = ρ.val.hom a ∧ (B : PSL2) = ρ.val.hom (b 1) ∧
      Matrix.trace A.val = x * y + z ∧ Matrix.trace B.val = y ∧ Matrix.trace (A*B).val = x ∧
      IsAxial (ρ.val.hom a) ∧ ¬ Commute (ρ.val.hom a) (ρ.val.hom (b 1)) := by
  dsimp
  obtain ⟨Lifts,hLifts,hProdL,hX,hY,hZ⟩ :=
    marked_trace_lifts_of_reference_peripheral_triple R P L ρ b hProd hLabel hNon
  let A := Lifts 0 * (Lifts 1)⁻¹
  let B := Lifts 1
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hQ : q A = ρ.val.hom (b 0 * (b 1)⁻¹) := by
    dsimp only [A]
    rw [map_mul,map_inv,map_mul,map_inv]
    change (Lifts 0 : PSL2) * (Lifts 1 : PSL2)⁻¹ = _
    rw [hLifts 0,hLifts 1]
  have hAB : A * B = Lifts 0 := by dsimp only [A,B]; group
  have hC : Lifts 0 * Lifts 1 = (Lifts 2)⁻¹ := by
    calc
      _ = (Lifts 0 * Lifts 1 * Lifts 2) * (Lifts 2)⁻¹ := by group
      _ = _ := by rw [hProdL,one_mul]
  have hTrace : Matrix.trace A.val =
      (2 * Real.cosh (L 0 / 2)) * (2 * Real.cosh (L 1 / 2)) + 2 * Real.cosh (L 2 / 2) := by
    have he := peripheral_trace_mul_inverse (Lifts 0) (Lifts 1)
    rw [hC,trace_inv,hX,hY,hZ] at he
    change -(2 * Real.cosh (L 2 / 2)) + Matrix.trace A.val = _ at he
    linarith only [he]
  have hx : 2 ≤ 2 * Real.cosh (L 0 / 2) := by linarith [Real.one_le_cosh (L 0 / 2)]
  have hy : 2 ≤ 2 * Real.cosh (L 1 / 2) := by linarith [Real.one_le_cosh (L 1 / 2)]
  have hz : 2 ≤ 2 * Real.cosh (L 2 / 2) := by linarith [Real.one_le_cosh (L 2 / 2)]
  have hTr : 2 < Matrix.trace A.val := by
    rw [hTrace]
    nlinarith only [hx,hy,hz,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  refine ⟨A,B,hQ,hLifts 1,hTrace,hY,by change Matrix.trace (A * B).val = _; rw [hAB,hX],?_,?_⟩
  · rw [← hQ]
    exact (isAxial_mk_iff A).mpr (by rwa [abs_of_pos (zero_lt_two.trans hTr)])
  · intro h
    have hOrig : Commute (b 0 * (b 1)⁻¹) (b 1) := ρ.property.faithful
      (by simpa only [map_mul,map_inv] using h.eq)
    have he : (b 0 * (b 1)⁻¹) * b 1 = b 0 := by group
    exact hNon (he ▸ hOrig.mul_left (Commute.refl (b 1)))

private theorem trace_diagonal_mul (l : ℝ) (B : SL(2, ℝ)) :
    Matrix.trace (diagonal l * B).val =
      Real.exp (l / 2) * B 0 0 + Real.exp (-(l / 2)) * B 1 1 := by
  change Matrix.trace ((diagonal l).val * B.val) = _
  simp [WP.Geometry.HyperbolicCollar.diagonal_val, Matrix.trace_fin_two,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Real.exp_neg]

private theorem pants_diagonal_character_entries (l : ℝ) (hl : 0 < l)
    (B C : SL(2, ℝ)) (hTrace : Matrix.trace B.val = Matrix.trace C.val)
    (hProd : Matrix.trace (diagonal l * B).val = Matrix.trace (diagonal l * C).val) :
    B 0 0 = C 0 0 ∧ B 1 1 = C 1 1 := by
  let a := Real.exp (l / 2)
  let b := Real.exp (-(l / 2))
  have hab : b < a := Real.exp_lt_exp.mpr (by linarith only [hl])
  have hD : B 0 0 + B 1 1 = C 0 0 + C 1 1 := by
    simpa only [Matrix.trace_fin_two] using hTrace
  rw [trace_diagonal_mul,trace_diagonal_mul] at hProd
  change a * B 0 0 + b * B 1 1 = a * C 0 0 + b * C 1 1 at hProd
  have h00 : B 0 0 = C 0 0 := by
    have hz : (a-b) * (B 0 0-C 0 0) = 0 := by linear_combination hProd - b*hD
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab.ne'))
  exact ⟨h00,by linarith only [hD,h00]⟩

/-- The positive diagonals and the opposite off-diagonal signs follow
from the exact signed pants character, also on every mixed cusp face. -/
theorem actual_pants_normalized_partner_signs
    (l : ℝ) (hl : 0 < l) (B : SL(2, ℝ)) (x y z : ℝ)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hA : Matrix.trace (diagonal l).val = x * y + z)
    (hB : Matrix.trace B.val = y) (hAB : Matrix.trace (diagonal l * B).val = x) :
    0 < B 0 0 ∧ 0 < B 1 1 ∧ B 0 1 * B 1 0 < 0 := by
  let a := Real.exp (l / 2)
  let b := Real.exp (-(l / 2))
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (half_pos hl)
  have hb : b < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hl])
  have ha₀ : 0 < a := Real.exp_pos _
  have hb₀ : 0 < b := Real.exp_pos _
  have hab : a*b = 1 := by
    change Real.exp (l/2) * Real.exp (-(l/2)) = 1
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have htr : a+b = x * y + z := by
    have he := hA
    rw [trace_diagonal,Real.cosh_eq] at he
    change 2 * ((a+b)/2) = x * y + z at he
    linarith only [he]
  have hxy : x*y < a := by linarith only [htr,hb,hz]
  have haY : y < a*x := by
    have hm := mul_lt_mul_of_pos_right hxy (show 0 < x by linarith only [hx])
    have hx₂ : 1 ≤ x*x := by nlinarith [sq_nonneg (x-2)]
    have he := mul_le_mul_of_nonneg_right hx₂ (show 0 ≤ y by linarith only [hy])
    nlinarith only [hm,he]
  have haX : x < a*y := by
    have hm := mul_lt_mul_of_pos_right hxy (show 0 < y by linarith only [hy])
    have hy₂ : 1 ≤ y*y := by nlinarith [sq_nonneg (y-2)]
    have he := mul_le_mul_of_nonneg_right hy₂ (show 0 ≤ x by linarith only [hx])
    nlinarith only [hm,he]
  rw [Matrix.trace_fin_two] at hB
  rw [trace_diagonal_mul] at hAB
  change a * B 0 0 + b * B 1 1 = x at hAB
  have h₀ : 0 < B 0 0 := by
    have hm := mul_lt_mul_of_pos_left haY hb₀
    have he : b*(a*x) = x := by rw [← mul_assoc,mul_comm b a,hab,one_mul]
    rw [he] at hm
    have hEq : (a-b) * B 0 0 = x-b*y := by linear_combination hAB-b*hB
    exact pos_of_mul_pos_right (hEq.symm ▸ sub_pos.mpr hm) (by linarith only [ha,hb])
  have h₁ : 0 < B 1 1 := by
    have hEq : (a-b) * B 1 1 = a*y-x := by linear_combination a*hB-hAB
    exact pos_of_mul_pos_right (hEq.symm ▸ sub_pos.mpr haX) (by linarith only [ha,hb])
  have hBound : B 0 0 * B 1 1 < 1 := by
    have h₀' : a * B 0 0 < x := by linarith only [hAB,mul_pos hb₀ h₁]
    have h₁' : B 1 1 ≤ y := by linarith only [hB,h₀]
    have hlt := mul_lt_mul_of_pos_right h₀' h₁
    have hle := mul_le_mul_of_nonneg_left h₁' (show 0 ≤ x by linarith only [hx])
    have he : a * (B 0 0 * B 1 1) < a * 1 := by
      rw [← mul_assoc,mul_one]
      exact hlt.trans (hle.trans_lt hxy)
    exact (mul_lt_mul_iff_right₀ ha₀).mp he
  have hdet := B.property
  rw [Matrix.det_fin_two] at hdet
  change B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 at hdet
  exact ⟨h₀,h₁,by linarith only [hdet,hBound]⟩

/-- For a positive axial first matrix, the character traces determine
its normalized partner once the signed nonzero upper entry is fixed. -/
theorem actual_signed_normalized_axial_second_matrix_eq (l : ℝ) (hl : 0 < l)
    (B C : SL(2, ℝ)) (hUp : B 0 1 = C 0 1) (hNZ : B 0 1 ≠ 0)
    (hTrace : Matrix.trace B.val = Matrix.trace C.val)
    (hProd : Matrix.trace (diagonal l * B).val = Matrix.trace (diagonal l * C).val) : B = C := by
  obtain ⟨h00,h11⟩ := pants_diagonal_character_entries l hl B C hTrace hProd
  have hDetB := B.property
  have hDetC := C.property
  rw [Matrix.det_fin_two] at hDetB hDetC
  change B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 at hDetB
  change C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 at hDetC
  have h10 : B 1 0 = C 1 0 := by
    rw [← h00,← h11,← hUp] at hDetC
    have hz : B 0 1 * (B 1 0 - C 1 0) = 0 := by linear_combination hDetC - hDetB
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hNZ)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

end WP.V5.Local.BorderedWP.TraceCoordinates
