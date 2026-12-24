import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Topology.Algebra.Group.Matrix

/-! A selected expanding eigenline gives an upper triangular frame
which stays regular at the original unipotent endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- Fix the cusp-width one normalization without dividing by the
collapsing difference of the two hyperbolic eigenvalues. -/
def pinchingUpperTriangularFrame (g : SL(2, ℝ)) (r : ℝ) (hb : 0 < g 0 1) : SL(2, ℝ) :=
  let s := Real.sqrt (g 0 1)
  let e := (r - g 0 0) / g 0 1
  ⟨!![s,0;e*s,s⁻¹],by
    rw [Matrix.det_fin_two]
    change s*s⁻¹-0*(e*s)=1
    rw [zero_mul,sub_zero,mul_inv_cancel₀ (Real.sqrt_pos.mpr hb).ne']⟩

/-- This model acts by `x ↦ r² x + r` and specializes to the actual
unit-width unipotent at `r = 1`. -/
def pinchingUpperTriangularDeck (r : ℝ) (h : r ≠ 0) : SL(2, ℝ) :=
  ⟨!![r,1;0,r⁻¹],by
    rw [Matrix.det_fin_two]
    change r*r⁻¹-1*0=1
    rw [mul_zero,sub_zero,mul_inv_cancel₀ h]⟩

theorem pinching_upper_triangular_deck_action (r : ℝ) (h : r ≠ 0) (z : ℍ) :
    ((pinchingUpperTriangularDeck r h • z : ℍ) : ℂ) = (r : ℂ)^2 * (z : ℂ) + r := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((r : ℂ) * (z : ℂ) + 1) / (0 * (z : ℂ) + ((r⁻¹ : ℝ) : ℂ)) = _
  simp only [zero_mul, zero_add, Complex.ofReal_inv, div_inv_eq_mul]
  ring

/-- The original marked matrix has this regular normalization whenever
its trace determines r and its signed cusp-width entry is positive. -/
theorem pinching_upper_triangular_frame_conjugacy (g : SL(2, ℝ)) (r : ℝ)
    (hr : r ≠ 0) (hb : 0 < g 0 1) (hTrace : Matrix.trace g.val = r+r⁻¹) :
    g * pinchingUpperTriangularFrame g r hb =
      pinchingUpperTriangularFrame g r hb * pinchingUpperTriangularDeck r hr := by
  let b := g 0 1
  let e := (r - g 0 0) / b
  let s := Real.sqrt b
  have hb' : 0 < b := hb
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hsq : s^2 = b := Real.sq_sqrt hb.le
  have hT : g 0 0 + g 1 1 = r + r⁻¹ := by simpa only [Matrix.trace_fin_two] using hTrace
  have hDet : g 0 0 * g 1 1 - b * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hInv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  have he : b*e = r-g 0 0 := by
    dsimp only [e]
    field_simp [hb'.ne']
  have hLow : g 1 0 + g 1 1*e = r*e := by
    apply mul_left_cancel₀ hb'.ne'
    calc
      b * (g 1 0 + g 1 1*e) = b*g 1 0 + g 1 1*(b*e) := by ring
      _ = r*(b*e) := by rw [he]; linear_combination (-hDet) + r*hT + hInv
      _ = _ := by ring
  have hDiag : g 1 1 = e*b + r⁻¹ := by rw [mul_comm e b,he]; linarith only [hT]
  apply Subtype.ext
  change g.val * (pinchingUpperTriangularFrame g r hb).val =
    (pinchingUpperTriangularFrame g r hb).val * (pinchingUpperTriangularDeck r hr).val
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change g 0 0*s + b*(e*s) = s*r + 0*0
    rw [show b*(e*s) = (b*e)*s by ring,he]
    ring
  · change g 0 0*0 + b*s⁻¹ = s*1 + 0*r⁻¹
    rw [zero_mul,mul_zero,zero_add,mul_one,add_zero,← hsq,pow_two,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  · change g 1 0*s + g 1 1*(e*s) = e*s*r + s⁻¹*0
    rw [show g 1 0*s + g 1 1*(e*s) = (g 1 0 + g 1 1*e)*s by ring,hLow]
    ring
  · change g 1 0*0 + g 1 1*s⁻¹ = e*s*1 + s⁻¹*r⁻¹
    rw [hDiag,← hsq,pow_two]
    field_simp [hs.ne']
    <;> ring

/-- The original frame has no singularity as the input tends to the
unit-width cusp. -/
theorem pinching_upper_triangular_frame_continuous {T : Type*} [TopologicalSpace T]
    (g : T → SL(2, ℝ)) (r : T → ℝ) (hg : Continuous g) (hr : Continuous r)
    (hb : ∀ p, 0 < g p 0 1) :
    Continuous (fun p => pinchingUpperTriangularFrame (g p) (r p) (hb p)) := by
  have hEntry (i j : Fin 2) : Continuous (fun p => g p i j) := by
    have h : Continuous (fun G : SL(2, ℝ) => G i j) := by fun_prop
    exact h.comp hg
  let b (p : T) := g p 0 1
  let s (p : T) := Real.sqrt (b p)
  let e (p : T) := (r p - g p 0 0) / b p
  have hs : Continuous s := Real.continuous_sqrt.comp (hEntry 0 1)
  have he : Continuous e := (hr.sub (hEntry 0 0)).div (hEntry 0 1) (fun p => (hb p).ne')
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hs
  · exact continuous_const
  · exact he.mul hs
  · exact hs.inv₀ (fun p => (Real.sqrt_pos.mpr (hb p)).ne')

theorem pinching_upper_triangular_frame_unit_cusp (g : SL(2, ℝ))
    (ha : g 0 0 = 1) (hb : g 0 1 = 1) :
    pinchingUpperTriangularFrame g 1 (hb.symm ▸ zero_lt_one) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pinchingUpperTriangularFrame,ha,hb]

end WP.V5.Spectral.SchulzeExact
