import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Polynomial mirror coordinates for exactly `u'' = 6u² - 6z`.
These are the regularizing coordinates of Hu--Yan, Section 2, rescaled to the
normalization used here. The identities below are checked in the field, rather
than imported from the paper's `u'' = 6u² + z` normalization. -/
noncomputable section
namespace WP.Analysis.PainleveMirror

def thetaField (z t q : ℂ) : ℂ :=
  1 - (3 / 2 : ℂ) * z * t ^ 4 - (3 / 2 : ℂ) * t ^ 5 - (1 / 2 : ℂ) * q * t ^ 6

def xiField (z t q : ℂ) : ℂ :=
  (9 / 2 : ℂ) * z ^ 2 * t + (27 / 2 : ℂ) * z * t ^ 2 +
  (9 + 6 * z * q) * t ^ 3 + (15 / 2 : ℂ) * q * t ^ 4 + (3 / 2 : ℂ) * q ^ 2 * t ^ 5

def velocity (z t q : ℂ) : ℂ :=
  -2 * t ^ (-3 : ℤ) + 3 * z * t + 3 * t ^ 2 + q * t ^ 3

def recoverXi (z t v : ℂ) : ℂ :=
  (v + 2 * t ^ (-3 : ℤ) - 3 * z * t - 3 * t ^ 2) / t ^ 3

@[simp] theorem thetaField_zero (z q : ℂ) : thetaField z 0 q = 1 := by
  simp [thetaField]

@[simp] theorem xiField_zero (z q : ℂ) : xiField z 0 q = 0 := by
  simp [xiField]

theorem velocity_thetaField (z t q : ℂ) (ht : t ≠ 0) :
    -2 * t ^ (-3 : ℤ) * thetaField z t q = velocity z t q := by
  simp only [thetaField, velocity, zpow_neg, zpow_ofNat]
  field_simp
  ring

theorem velocity_differential (z t q : ℂ) (ht : t ≠ 0) :
    3 * t + (6 * t ^ (-4 : ℤ) + 3 * z + 6 * t + 3 * q * t ^ 2) * thetaField z t q +
      t ^ 3 * xiField z t q = 6 * (t ^ (-2 : ℤ)) ^ 2 - 6 * z := by
  simp only [thetaField, xiField, zpow_neg, zpow_ofNat]
  field_simp
  ring

theorem recoverXi_velocity (z t q : ℂ) (ht : t ≠ 0) :
    recoverXi z t (velocity z t q) = q := by
  unfold recoverXi velocity
  field_simp
  ring

theorem velocity_recoverXi (z t v : ℂ) (ht : t ≠ 0) :
    velocity z t (recoverXi z t v) = v := by
  unfold recoverXi velocity
  field_simp
  ring

/-- The actual PI energy polynomial in value/velocity coordinates. -/
def energy (z u v : ℂ) : ℂ := v ^ 2 - 4 * u ^ 3 + 12 * z * u

theorem thetaField_energy (z t q : ℂ) (ht : t ≠ 0) :
    thetaField z t q ^ 2 =
      1 - 3 * z * t ^ 4 + (1 / 4 : ℂ) * energy z (t ^ (-2 : ℤ)) (velocity z t q) * t ^ 6 := by
  simp only [thetaField, energy, velocity, zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- Subtracting the explicitly known simple-pole part of the energy leaves a
polynomial in the mirror variables. -/
theorem regularized_energy (z t q : ℂ) (ht : t ≠ 0) :
    energy z (t ^ (-2 : ℤ)) (velocity z t q) + 12 / t =
      -4 * q + 9 * z ^ 2 * t ^ 2 + 18 * z * t ^ 3 + (9 + 6 * z * q) * t ^ 4 +
        6 * q * t ^ 5 + q ^ 2 * t ^ 6 := by
  simp only [energy, velocity, zpow_neg, zpow_ofNat]
  field_simp
  ring

end WP.Analysis.PainleveMirror
