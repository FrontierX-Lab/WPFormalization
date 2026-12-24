import Papers.WP.Proof.Local.ConformalWitness.NativeGeodesicFlow
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification

/-! The contracting and expanding shears of the physical unit-speed flow. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

open AxisClassification

def lower (s : ℝ) : SL(2, ℝ) := ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩

def up (s : ℝ) : PSL2 := QuotientGroup.mk (unipotent s)
def dn (s : ℝ) : PSL2 := QuotientGroup.mk (lower s)
def motion (t : ℝ) : PSL2 := QuotientGroup.mk (diagonal t)

@[simp] theorem up_zero : up 0 = 1 := by
  have e : unipotent 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent]
  rw [up, e, QuotientGroup.mk_one]

@[simp] theorem dn_zero : dn 0 = 1 := by
  have e : lower 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower]
  rw [dn, e, QuotientGroup.mk_one]

theorem up_add (r s : ℝ) : up (r+s) = up r * up s := by
  have e : unipotent (r+s) = unipotent r * unipotent s := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  rw [up, e, QuotientGroup.mk_mul]
  rfl

theorem dn_add (r s : ℝ) : dn (r+s) = dn r * dn s := by
  have e : lower (r+s) = lower r * lower s := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lower, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  rw [dn, e, QuotientGroup.mk_mul]
  rfl

theorem motion_add (r s : ℝ) : motion (r+s) = motion r * motion s := by
  rw [motion, diagonal_add, QuotientGroup.mk_mul]
  rfl

@[simp] theorem motion_zero : motion 0 = 1 := by
  apply mul_left_cancel (a := motion 0)
  rw [← motion_add, add_zero, mul_one]

@[fun_prop] theorem continuous_up : Continuous up := by
  apply QuotientGroup.continuous_mk.comp (f := unipotent)
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun s : ℝ => (unipotent s).val i j)
  fin_cases i <;> fin_cases j <;> simp only [unipotent] <;> fun_prop

@[fun_prop] theorem continuous_dn : Continuous dn := by
  apply QuotientGroup.continuous_mk.comp (f := lower)
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun s : ℝ => (lower s).val i j)
  fin_cases i <;> fin_cases j <;> simp only [lower] <;> fun_prop

theorem up_motion (r t : ℝ) : up r * motion t = motion t * up (r * Real.exp (-t)) := by
  have e : unipotent r * diagonal t = diagonal t * unipotent (r * Real.exp (-t)) := by
    have he : Real.exp (-t) = (Real.exp (t/2))⁻¹ * (Real.exp (t/2))⁻¹ := by
      rw [Real.exp_neg, ← mul_inv, ← Real.exp_add, add_halves]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent, diagonal_val, Matrix.mul_apply, Fin.sum_univ_two, he]
    field_simp
  simp only [up, motion, ← QuotientGroup.mk_mul, e]

theorem dn_motion (r t : ℝ) : dn r * motion t = motion t * dn (r * Real.exp t) := by
  have e : lower r * diagonal t = diagonal t * lower (r * Real.exp t) := by
    have he : Real.exp t = Real.exp (t/2) * Real.exp (t/2) := by
      rw [← Real.exp_add, add_halves]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lower, diagonal_val, Matrix.mul_apply, Fin.sum_univ_two, he]
    field_simp
  simp only [dn, motion, ← QuotientGroup.mk_mul, e]

end WP.V5.Local.ConformalWitness.Hopf
