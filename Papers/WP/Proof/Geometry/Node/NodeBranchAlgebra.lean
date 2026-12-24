import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! The actual two-branch polynomial algebra of the affine equation XY = 0.
Mathlib's `K[X][Y]` is the iterated polynomial ring; its first coordinate is
`C X` and its second coordinate is `Y`. The branch algebra consists of pairs
of genuine univariate polynomials with equal values at the origin.
-/
noncomputable section
namespace WP.Geometry.NodeAlgebra
open Polynomial
open scoped Polynomial.Bivariate

variable (K : Type*) [CommRing K]

def atOrigin : K[X] →ₐ[K] K where
  __ := Polynomial.constantCoeff
  commutes' _ := by simp [Polynomial.algebraMap_eq]

def leftRestriction : K[X][Y] →ₐ[K] K[X] where
  __ := Polynomial.constantCoeff
  commutes' _ := by simp [Polynomial.algebraMap_eq]

def rightRestriction : K[X][Y] →ₐ[K] K[X] := Polynomial.mapAlgHom (atOrigin K)

@[simp] theorem atOrigin_apply (p : K[X]) : atOrigin K p = p.coeff 0 := rfl

@[simp] theorem leftRestriction_apply (f : K[X][Y]) :
    leftRestriction K f = f.coeff 0 := rfl

@[simp] theorem rightRestriction_coeff (f : K[X][Y]) (i : ℕ) :
    (rightRestriction K f).coeff i = (f.coeff i).coeff 0 := by
  simp [rightRestriction]

/-- The fibre algebra K[T] ×_K K[T], with both maps being evaluation at zero. -/
def branchAlgebra : Subalgebra K (K[X] × K[X]) :=
  AlgHom.equalizer
    ((atOrigin K).comp (AlgHom.fst K K[X] K[X]))
    ((atOrigin K).comp (AlgHom.snd K K[X] K[X]))

@[simp] theorem mem_branchAlgebra (p : K[X] × K[X]) :
    p ∈ branchAlgebra K ↔ p.1.coeff 0 = p.2.coeff 0 := by simp [branchAlgebra]

theorem mem_branchAlgebra_iff_eval_zero (p : K[X] × K[X]) :
    p ∈ branchAlgebra K ↔ p.1.eval 0 = p.2.eval 0 := by
  simpa only [Polynomial.coeff_zero_eq_eval_zero] using mem_branchAlgebra K p

def restrictBranches : K[X][Y] →ₐ[K] branchAlgebra K :=
  ((leftRestriction K).prod (rightRestriction K)).codRestrict (branchAlgebra K) (by
    intro f
    change (leftRestriction K f).coeff 0 = (rightRestriction K f).coeff 0
    simp)

@[simp] theorem restrictBranches_fst (f : K[X][Y]) :
    (restrictBranches K f).val.1 = leftRestriction K f := rfl

@[simp] theorem restrictBranches_snd (f : K[X][Y]) :
    (restrictBranches K f).val.2 = rightRestriction K f := rfl

@[simp] theorem rightRestriction_C (p : K[X]) :
    rightRestriction K (C p) = C (p.coeff 0) := by
  simp [rightRestriction]

@[simp] theorem rightRestriction_map_C (p : K[X]) :
    rightRestriction K (p.map Polynomial.C) = p := by
  ext i
  simp [rightRestriction_coeff, Polynomial.coeff_map]

@[simp] theorem leftRestriction_map_C (p : K[X]) :
    leftRestriction K (p.map Polynomial.C) = C (p.coeff 0) := by
  simp [Polynomial.coeff_map]

/-- An explicit preimage of a compatible pair: p(X) + q(Y) − q(0). -/
def gluePolynomial (p : branchAlgebra K) : K[X][Y] :=
  C p.val.1 + p.val.2.map Polynomial.C - C (C (p.val.2.coeff 0))

theorem restrictBranches_gluePolynomial (p : branchAlgebra K) :
    restrictBranches K (gluePolynomial K p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · simp [gluePolynomial]
  · have hp : p.val.1.coeff 0 = p.val.2.coeff 0 := p.property
    simp [gluePolynomial, hp]

theorem restrictBranches_surjective : Function.Surjective (restrictBranches K) :=
  fun p => ⟨gluePolynomial K p, restrictBranches_gluePolynomial K p⟩

end WP.Geometry.NodeAlgebra
