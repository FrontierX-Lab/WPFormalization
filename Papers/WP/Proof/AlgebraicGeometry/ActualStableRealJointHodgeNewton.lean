import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointActual
import Mathlib.Tactic.LinearCombination

/-! The degree-nine Newton class of four Chern classes on the unmarked genus-four
atlas. The identity retains all four coefficients of the product with the dual. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Newton

section Ring

variable {R : Type*} [CommRing R] (a b c d : R)

/-- The Newton sums for a rank-four bundle, from its first four Chern classes. -/
def power : ℕ → R
  | 0 => 4
  | 1 => a
  | 2 => a ^ 2 - 2 * b
  | 3 => a ^ 3 - 3 * a * b + 3 * c
  | n + 4 => a * power (n + 3) - b * power (n + 2) + c * power (n + 1) - d * power n

def total (t : R) := 1 + a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4

def q₂ (a b : R) := 2 * b - a ^ 2
def q₄ := 2 * d - 2 * a * c + b ^ 2
def q₆ (b c d : R) := 2 * b * d - c ^ 2
def q₈ (d : R) := d ^ 2

theorem total_dual (t : R) :
    total a b c d t * total a b c d (-t) - 1 =
      q₂ a b * t ^ 2 + q₄ a b c d * t ^ 4 + q₆ b c d * t ^ 6 + q₈ d * t ^ 8 := by
  unfold total q₂ q₄ q₆ q₈
  ring

local notation "p" => power a b c d

private theorem recurrence (n : ℕ) :
    p (n + 4) - a * p (n + 3) + b * p (n + 2) - c * p (n + 1) + d * p n = 0 := by
  rw [power]
  ring

/-- A polynomial identity over the integers. Multiply the Newton recurrence by
the polynomial with opposite odd signs to eliminate the even Newton sums. -/
theorem nine :
    p 9 = -(q₂ a b * p 7 + q₄ a b c d * p 5 + q₆ b c d * p 3 + q₈ d * p 1) := by
  unfold q₂ q₄ q₆ q₈
  linear_combination recurrence a b c d 5 + a * recurrence a b c d 4 +
    b * recurrence a b c d 3 + c * recurrence a b c d 2 + d * recurrence a b c d 1

end Ring

private theorem integrate {R : Type} [CommRing R] [Algebra ℝ R]
    (I : R →ₗ[ℝ] ℝ) (a b c d : R) :
    I (power a b c d 9) =
      -(I (q₂ a b * power a b c d 7) + I (q₄ a b c d * power a b c d 5) +
        I (q₆ b c d * power a b c d 3) + I (q₈ d * power a b c d 1)) := by
  rw [nine,map_neg,map_add,map_add,map_add]

open StableReal.Joint WP.Geometry.Cohomology

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

theorem stable : 2 < 2 * 4 + 0 := by decide

abbrev Class (i : ℕ) := (charts stable).C.evenClass i

def lift {i : ℕ} (x : Class i) : Carrier stable :=
  DirectSum.of (charts stable).C.evenClass i x

variable (x : Class 1) (y : Class 2) (z : Class 3) (w : Class 4)

local notation "a" => lift x
local notation "b" => lift y
local notation "c" => lift z
local notation "d" => lift w
local notation "p" => power a b c d

/-- The degree of the ninth component of the Chern character. -/
def degree : ℝ := actualIntegral stable (p 9) / (Nat.factorial 9 : ℝ)

/-- The integrated Newton identity on the actual compact genus-four charts. -/
theorem degree_eq :
    degree x y z w =
      -(actualIntegral stable (q₂ a b * p 7) + actualIntegral stable (q₄ a b c d * p 5) +
        actualIntegral stable (q₆ b c d * p 3) + actualIntegral stable (q₈ d * p 1)) /
        (Nat.factorial 9 : ℝ) := by
  exact congrArg (· / (Nat.factorial 9 : ℝ)) (integrate (actualIntegral stable) a b c d)

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Newton
