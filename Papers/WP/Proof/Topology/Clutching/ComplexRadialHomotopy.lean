import Papers.WP.Proof.Topology.Clutching.ComplexPhase
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
namespace WP.ComplexPhaseHomotopy
open WP.CircleLift Set Topology ContinuousMap
open scoped unitInterval

/-- The actual punctured plane with its original complex-subspace topology. -/
abbrev PuncturedComplex := {z : ℂ // z ≠ 0}

def nonzeroOne : PuncturedComplex := ⟨1,one_ne_zero⟩

def circleInclusion : C(Circle,PuncturedComplex) :=
  ⟨fun z => ⟨z,z.coe_ne_zero⟩,continuous_subtype_val.subtype_mk _⟩

def radialProjection : C(PuncturedComplex,Circle) :=
  phaseMap ⟨Subtype.val,continuous_subtype_val⟩ (fun z => z.2)

theorem radialProjection_inclusion (z : Circle) : radialProjection (circleInclusion z) = z :=
  phase_of_circle z

theorem radialProjection_one : radialProjection nonzeroOne = 1 := radialProjection_inclusion 1

theorem circleInclusion_one : circleInclusion 1 = nonzeroOne := rfl

def radialCoefficient (s : I) (z : PuncturedComplex) : ℝ :=
  (1-(s:ℝ)) + (s:ℝ)/‖(z:ℂ)‖

theorem radialCoefficient_pos (s : I) (z : PuncturedComplex) : 0 < radialCoefficient s z := by
  have hn : 0 < ‖(z:ℂ)‖ := norm_pos_iff.mpr z.2
  by_cases hs : (s:ℝ)=0
  · simp [radialCoefficient,hs]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.2.2)
      (div_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) hn)

theorem radialCoefficient_continuous : Continuous (fun p : I × PuncturedComplex =>
    radialCoefficient p.1 p.2) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).div
      (continuous_subtype_val.comp continuous_snd).norm
      (fun p => norm_ne_zero_iff.mpr p.2.2))

/-- Actual radial deformation through nonzero complex numbers. -/
def radialDeformation (s : I) (z : PuncturedComplex) : PuncturedComplex :=
  ⟨(radialCoefficient s z : ℂ) * (z:ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (radialCoefficient_pos s z))) z.2⟩

theorem radialDeformation_continuous : Continuous (fun p : I × PuncturedComplex =>
    radialDeformation p.1 p.2) :=
  ((Complex.continuous_ofReal.comp radialCoefficient_continuous).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem radialDeformation_zero (z : PuncturedComplex) : radialDeformation 0 z = z := by
  apply Subtype.ext
  simp [radialDeformation,radialCoefficient]

theorem radialDeformation_one (z : PuncturedComplex) :
    radialDeformation 1 z = circleInclusion (radialProjection z) := by
  apply Subtype.ext
  change ((radialCoefficient 1 z : ℝ) : ℂ) * (z:ℂ) = (z:ℂ) / (‖(z:ℂ)‖ : ℂ)
  simp [radialCoefficient,div_eq_mul_inv,mul_comm]

theorem radialDeformation_circle (s : I) (z : Circle) :
    radialDeformation s (circleInclusion z) = circleInclusion z := by
  apply Subtype.ext
  change ((radialCoefficient s (circleInclusion z) : ℝ) : ℂ) * (z:ℂ) = (z:ℂ)
  have h : radialCoefficient s (circleInclusion z) = 1 := by
    change (1-(s:ℝ))+(s:ℝ)/‖(z:ℂ)‖ = 1
    rw [Circle.norm_coe,div_one]
    ring
  rw [h,Complex.ofReal_one,one_mul]

/-- A genuine deformation retraction fixing every original circle point throughout. -/
def radialHomotopy : (ContinuousMap.id PuncturedComplex).Homotopy
    (circleInclusion.comp radialProjection) where
  toFun p := radialDeformation p.1 p.2
  continuous_toFun := radialDeformation_continuous
  map_zero_left := radialDeformation_zero
  map_one_left := radialDeformation_one

def puncturedCircleHomotopyEquiv : PuncturedComplex ≃ₕ Circle where
  toFun := radialProjection
  invFun := circleInclusion
  left_inv := ⟨radialHomotopy.symm⟩
  right_inv := by
    have h : radialProjection.comp circleInclusion = ContinuousMap.id Circle := by
      apply DFunLike.ext
      intro z
      exact radialProjection_inclusion z
    rw [h]

end WP.ComplexPhaseHomotopy
