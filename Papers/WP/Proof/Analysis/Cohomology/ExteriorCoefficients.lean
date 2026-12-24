import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four coefficients of the rank-two exterior algebra

Mathlib's `QuaternionAlgebra R 0 0 0` has relations `x² = y² = 0` and
`y*x = -x*y`. Its existing four-coordinate ring and `R`-algebra instances
therefore give the exterior coefficient algebra without new ring axioms.
The projection lemmas below fix the exact multiplication convention.
This module does not identify any geometric differential-form objects.
-/

namespace WP.Geometry.ExteriorCoefficients

/-- The scalar, two one-generator, and oriented two-generator coefficients. -/
abbrev Coeff2 (R : Type*) [Zero R] := QuaternionAlgebra R 0 0 0

namespace Coeff2

variable {R : Type*} [CommRing R]

/-- Scalar coefficient. -/
abbrev scalar (a : Coeff2 R) : R := a.re
/-- Coefficient of the first generator. -/
abbrev x (a : Coeff2 R) : R := a.imI
/-- Coefficient of the second generator. -/
abbrev y (a : Coeff2 R) : R := a.imJ
/-- Coefficient of the oriented product of the first and second generators. -/
abbrev xy (a : Coeff2 R) : R := a.imK

/-- Construct an element from its four coefficients. -/
def mk (a0 ax ay axy : R) : Coeff2 R := ⟨a0, ax, ay, axy⟩

@[ext] theorem ext {a b : Coeff2 R} (h0 : a.scalar = b.scalar)
    (hx : a.x = b.x) (hy : a.y = b.y) (hxy : a.xy = b.xy) : a = b :=
  QuaternionAlgebra.ext h0 hx hy hxy

@[simp] theorem scalar_mk (a0 ax ay axy : R) : (mk a0 ax ay axy).scalar = a0 := rfl
@[simp] theorem x_mk (a0 ax ay axy : R) : (mk a0 ax ay axy).x = ax := rfl
@[simp] theorem y_mk (a0 ax ay axy : R) : (mk a0 ax ay axy).y = ay := rfl
@[simp] theorem xy_mk (a0 ax ay axy : R) : (mk a0 ax ay axy).xy = axy := rfl
@[simp] theorem mk_coefficients (a : Coeff2 R) : mk a.scalar a.x a.y a.xy = a := rfl

@[simp] theorem scalar_zero : (0 : Coeff2 R).scalar = 0 := rfl
@[simp] theorem x_zero : (0 : Coeff2 R).x = 0 := rfl
@[simp] theorem y_zero : (0 : Coeff2 R).y = 0 := rfl
@[simp] theorem xy_zero : (0 : Coeff2 R).xy = 0 := rfl
@[simp] theorem scalar_one : (1 : Coeff2 R).scalar = 1 := rfl
@[simp] theorem x_one : (1 : Coeff2 R).x = 0 := rfl
@[simp] theorem y_one : (1 : Coeff2 R).y = 0 := rfl
@[simp] theorem xy_one : (1 : Coeff2 R).xy = 0 := rfl

@[simp] theorem scalar_add (a b : Coeff2 R) : (a + b).scalar = a.scalar + b.scalar := rfl
@[simp] theorem x_add (a b : Coeff2 R) : (a + b).x = a.x + b.x := rfl
@[simp] theorem y_add (a b : Coeff2 R) : (a + b).y = a.y + b.y := rfl
@[simp] theorem xy_add (a b : Coeff2 R) : (a + b).xy = a.xy + b.xy := rfl
@[simp] theorem scalar_neg (a : Coeff2 R) : (-a).scalar = -a.scalar := rfl
@[simp] theorem x_neg (a : Coeff2 R) : (-a).x = -a.x := rfl
@[simp] theorem y_neg (a : Coeff2 R) : (-a).y = -a.y := rfl
@[simp] theorem xy_neg (a : Coeff2 R) : (-a).xy = -a.xy := rfl
@[simp] theorem scalar_sub (a b : Coeff2 R) : (a - b).scalar = a.scalar - b.scalar := rfl
@[simp] theorem x_sub (a b : Coeff2 R) : (a - b).x = a.x - b.x := rfl
@[simp] theorem y_sub (a b : Coeff2 R) : (a - b).y = a.y - b.y := rfl
@[simp] theorem xy_sub (a b : Coeff2 R) : (a - b).xy = a.xy - b.xy := rfl

@[simp] theorem scalar_mul (a b : Coeff2 R) : (a * b).scalar = a.scalar * b.scalar := by
  simp [scalar]
@[simp] theorem x_mul (a b : Coeff2 R) : (a * b).x = a.scalar * b.x + a.x * b.scalar := by
  simp [x, scalar]
@[simp] theorem y_mul (a b : Coeff2 R) : (a * b).y = a.scalar * b.y + a.y * b.scalar := by
  simp [y, scalar]
@[simp] theorem xy_mul (a b : Coeff2 R) :
    (a * b).xy = a.scalar * b.xy + a.xy * b.scalar + a.x * b.y - a.y * b.x := by
  simp [xy, scalar, x, y]
  ring

@[simp] theorem scalar_smul (r : R) (a : Coeff2 R) : (r • a).scalar = r * a.scalar := rfl
@[simp] theorem x_smul (r : R) (a : Coeff2 R) : (r • a).x = r * a.x := rfl
@[simp] theorem y_smul (r : R) (a : Coeff2 R) : (r • a).y = r * a.y := rfl
@[simp] theorem xy_smul (r : R) (a : Coeff2 R) : (r • a).xy = r * a.xy := rfl

@[simp] theorem scalar_algebraMap (r : R) : (algebraMap R (Coeff2 R) r).scalar = r := rfl
@[simp] theorem x_algebraMap (r : R) : (algebraMap R (Coeff2 R) r).x = 0 := rfl
@[simp] theorem y_algebraMap (r : R) : (algebraMap R (Coeff2 R) r).y = 0 := rfl
@[simp] theorem xy_algebraMap (r : R) : (algebraMap R (Coeff2 R) r).xy = 0 := rfl

/-- Multiplication with the precise oriented cross term. -/
theorem mk_mul_mk (a0 ax ay axy b0 bx by₁ bxy : R) :
    mk a0 ax ay axy * mk b0 bx by₁ bxy =
      mk (a0*b0) (a0*bx+ax*b0) (a0*by₁+ay*b0)
        (a0*bxy+axy*b0+ax*by₁-ay*bx) := by
  apply ext <;> simp
  ring

/-- The parity automorphism negates degree-one coefficients only. -/
def parity : Coeff2 R ≃ₐ[R] Coeff2 R where
  toFun a := mk a.scalar (-a.x) (-a.y) a.xy
  invFun a := mk a.scalar (-a.x) (-a.y) a.xy
  left_inv a := by apply ext <;> simp
  right_inv a := by apply ext <;> simp
  map_mul' a b := by apply ext <;> simp <;> ring
  map_add' a b := by apply ext <;> simp <;> ring
  commutes' r := by apply ext <;> simp

@[simp] theorem scalar_parity (a : Coeff2 R) : (parity a).scalar = a.scalar := rfl
@[simp] theorem x_parity (a : Coeff2 R) : (parity a).x = -a.x := rfl
@[simp] theorem y_parity (a : Coeff2 R) : (parity a).y = -a.y := rfl
@[simp] theorem xy_parity (a : Coeff2 R) : (parity a).xy = a.xy := rfl

@[simp] theorem parity_parity (a : Coeff2 R) : parity (parity a) = a := by
  apply ext <;> simp

theorem parity_involutive : Function.Involutive (parity : Coeff2 R → Coeff2 R) :=
  parity_parity

/-- Zero degree-one coefficients imply parity invariance in every characteristic. -/
theorem parity_eq_self_of_zero_odd (a : Coeff2 R) (hx : a.x = 0) (hy : a.y = 0) :
    parity a = a := by
  apply ext <;> simp [hx, hy]

/-- Parity-fixed elements are central, even when two is not invertible.
The fixed-point condition makes the two degree-one coefficients two-torsion. -/
theorem mul_comm_of_parity_fixed (a b : Coeff2 R) (ha : parity a = a) : a * b = b * a := by
  have hx : -a.x = a.x := congrArg x ha
  have hy : -a.y = a.y := congrArg y ha
  apply ext
  · simp [mul_comm]
  · simp [mul_comm, add_comm]
  · simp [mul_comm, add_comm]
  · simp only [xy_mul]
    linear_combination -b.y * hx + b.x * hy

/-- In particular, an element with zero degree-one part commutes with all elements. -/
theorem mul_comm_of_zero_odd (a b : Coeff2 R) (hx : a.x = 0) (hy : a.y = 0) :
    a * b = b * a := mul_comm_of_parity_fixed a b (parity_eq_self_of_zero_odd a hx hy)

/-- Even-even commutation in the fixed-point formulation used by graded algebras. -/
theorem evencomm (a b : Coeff2 R) (ha : parity a = a) (_hb : parity b = b) :
    a * b = b * a := mul_comm_of_parity_fixed a b ha


/-- First exterior generator. -/
def eX : Coeff2 R := mk 0 1 0 0
/-- Second exterior generator. -/
def eY : Coeff2 R := mk 0 0 1 0
/-- Oriented top-degree generator. -/
def eXY : Coeff2 R := mk 0 0 0 1

@[simp] theorem eX_mul_eX : (eX : Coeff2 R) * eX = 0 := by
  apply ext <;> simp [eX]
@[simp] theorem eY_mul_eY : (eY : Coeff2 R) * eY = 0 := by
  apply ext <;> simp [eY]
@[simp] theorem eX_mul_eY : (eX : Coeff2 R) * eY = eXY := by
  apply ext <;> simp [eX, eY, eXY]
@[simp] theorem eY_mul_eX : (eY : Coeff2 R) * eX = -eXY := by
  apply ext <;> simp [eX, eY, eXY]
@[simp] theorem eXY_mul_eXY : (eXY : Coeff2 R) * eXY = 0 := by
  apply ext <;> simp [eXY]

theorem eXY_ne_zero [Nontrivial R] : (eXY : Coeff2 R) ≠ 0 := by
  intro h
  have he := congrArg xy h
  simp [eXY] at he

/-- A genuine degree-one coefficient squares to zero in every characteristic. -/
theorem degree_one_sq_zero (ax ay : R) : (mk 0 ax ay 0)^2 = 0 := by
  apply ext <;> simp [pow_two]
  ring

/-- The four coordinates give the full basis expansion over the coefficient ring. -/
theorem basis_expansion (a : Coeff2 R) :
    algebraMap R (Coeff2 R) a.scalar + a.x • eX + a.y • eY + a.xy • eXY = a := by
  apply ext <;> simp [eX, eY, eXY]

end Coeff2
end WP.Geometry.ExteriorCoefficients
