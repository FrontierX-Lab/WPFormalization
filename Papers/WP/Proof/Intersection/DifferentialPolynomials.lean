import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic

/-! Differential polynomials in the unbounded jet variables u, u_x, ... .
The evolutionary derivation attached to an arbitrary polynomial commutes with
spatial differentiation. The first two normalized KdV flows commute as actual
polynomial derivations. These constructions carry no intersection-theory input. -/

noncomputable section
namespace WP.Analysis.DifferentialPolynomials
open MvPolynomial

abbrev Jet := MvPolynomial ℕ ℚ

/-- Spatial differentiation sends each independent jet to the next jet. -/
def dx : Derivation ℚ Jet Jet := mkDerivation ℚ (fun i => X (i + 1))

@[simp] theorem dx_X (i : ℕ) : dx (X i) = X (i + 1) := mkDerivation_X _ _ _

/-- The evolutionary vector field with characteristic `p`. -/
def evolution (p : Jet) : Derivation ℚ Jet Jet :=
  mkDerivation ℚ (fun i => (dx : Jet → Jet)^[i] p)

@[simp] theorem evolution_X (p : Jet) (i : ℕ) :
    evolution p (X i) = (dx : Jet → Jet)^[i] p := mkDerivation_X _ _ _

theorem dx_evolution_commutator (p : Jet) : ⁅dx, evolution p⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [Derivation.commutator_apply, evolution_X, dx_X,
    Function.iterate_succ_apply', Derivation.zero_apply, sub_self]

theorem dx_evolution_commute (p : Jet) :
    Function.Commute (dx : Jet → Jet) (evolution p) := by
  intro q
  have h := congrArg (fun D : Derivation ℚ Jet Jet => D q) (dx_evolution_commutator p)
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using h

theorem evolution_iterate_dx (p q : Jet) (n : ℕ) :
    evolution p ((dx : Jet → Jet)^[n] q) =
      (dx : Jet → Jet)^[n] (evolution p q) :=
  ((dx_evolution_commute p).symm.iterate_right n) q

theorem iterate_dx_sub (p q : Jet) (n : ℕ) :
    (dx : Jet → Jet)^[n] (p - q) =
      (dx : Jet → Jet)^[n] p - (dx : Jet → Jet)^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

/-- The commutator of two evolutionary fields is evolutionary, with its exact
characteristic computed by the usual differential-polynomial bracket. -/
theorem evolution_commutator (p q : Jet) :
    ⁅evolution p, evolution q⁆ = evolution (evolution p q - evolution q p) := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [Derivation.commutator_apply, evolution_X, evolution_iterate_dx, iterate_dx_sub]

@[simp] theorem evolution_zero : evolution (0 : Jet) = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [evolution_X, Derivation.zero_apply]
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_zero]

/-- First KdV characteristic in the normalization used by the intersection
numbers: u*u_x + u_xxx/12. -/
def kdvOne : Jet := X 0 * X 1 + C (1 / 12) * X 3

/-- The next Gel'fand--Dikii flow, in the same time normalization. -/
def kdvTwo : Jet := C (1 / 2) * X 0 ^ 2 * X 1 +
  C (1 / 12) * X 0 * X 3 + C (1 / 6) * X 1 * X 2 + C (1 / 240) * X 5

/-- First nontrivial Gel'fand--Dikii density. -/
def densityTwo : Jet := C (1 / 2) * X 0 ^ 2 + C (1 / 12) * X 2

/-- Second density, including its derivative-square and fifth-order terms. -/
def densityThree : Jet := C (1 / 6) * X 0 ^ 3 + C (1 / 12) * X 0 * X 2 +
  C (1 / 24) * X 1 ^ 2 + C (1 / 240) * X 4

private theorem dx_two : dx (2 : Jet) = 0 := by
  change dx ((2 : ℕ) : Jet) = 0
  exact dx.map_natCast 2

theorem dx_densityTwo : dx densityTwo = kdvOne := by
  simp [densityTwo, kdvOne, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul]
  apply MvPolynomial.funext
  intro x
  simp

theorem dx_densityThree : dx densityThree = kdvTwo := by
  simp [densityThree, kdvTwo, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul]
  apply MvPolynomial.funext
  intro x
  simp
  ring

/-- The Lenard step for the second density, with all normalization constants
explicit. This identity is polynomial algebra on unbounded jets. -/
theorem lenard_densityTwo :
    5 * kdvTwo = X 1 * densityTwo + 2 * X 0 * dx densityTwo +
      C (1 / 4) * (dx : Jet → Jet)^[3] densityTwo := by
  simp only [densityTwo, kdvTwo, map_add, Derivation.leibniz,
    Derivation.leibniz_pow, MvPolynomial.derivation_C, dx_X,
    Function.iterate_succ_apply', Function.iterate_zero_apply,
    map_zero, smul_eq_mul, zero_mul, add_zero, zero_add]
  norm_num [dx_two]
  apply MvPolynomial.funext
  intro x
  simp
  ring

/-- The first two KdV evolutions commute on every differential polynomial. -/
theorem kdv_flows_commutator : ⁅evolution kdvOne, evolution kdvTwo⁆ = 0 := by
  rw [evolution_commutator]
  have h : evolution kdvOne kdvTwo - evolution kdvTwo kdvOne = 0 := by
    simp only [kdvOne, kdvTwo, map_add, Derivation.leibniz,
      Derivation.leibniz_pow, MvPolynomial.derivation_C, evolution_X, dx_X,
      Function.iterate_succ_apply', Function.iterate_zero_apply, map_zero,
      smul_eq_mul, zero_mul, add_zero, zero_add]
    norm_num [dx_two]
    apply MvPolynomial.funext
    intro x
    simp
    ring
  rw [h, evolution_zero]

theorem kdv_flows_commute :
    Function.Commute (evolution kdvOne : Jet → Jet) (evolution kdvTwo) := by
  intro p
  have h := congrArg (fun D : Derivation ℚ Jet Jet => D p) kdv_flows_commutator
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using h


end WP.Analysis.DifferentialPolynomials
