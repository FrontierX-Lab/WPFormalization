import Papers.WP.Proof.Geometry.Node.NodeBranchAlgebra
import Mathlib.Algebra.Polynomial.Div

/-! The exact kernel of restriction to both affine branches is the actual
principal ideal (XY). No comaximality or Chinese remainder hypothesis is used.
-/
noncomputable section
namespace WP.Geometry.NodeAlgebra
open Polynomial
open scoped Polynomial.Bivariate

variable (K : Type*) [CommRing K]

def innerX : K[X][Y] := C X
def outerY : K[X][Y] := Y
def nodeIdeal : Ideal K[X][Y] := Ideal.span {innerX K * outerY K}

@[simp] theorem leftRestriction_innerX : leftRestriction K (innerX K) = X := by
  simp [innerX]

@[simp] theorem leftRestriction_outerY : leftRestriction K (outerY K) = 0 := by
  simp [outerY]

@[simp] theorem rightRestriction_innerX : rightRestriction K (innerX K) = 0 := by
  simp [innerX]

@[simp] theorem rightRestriction_outerY : rightRestriction K (outerY K) = X := by
  simp [outerY, rightRestriction]

theorem not_isCoprime_coordinates [Nontrivial K] : ¬IsCoprime (innerX K) (outerY K) := by
  rintro ⟨a, b, h⟩
  have hzero := congrArg ((atOrigin K).comp (leftRestriction K)) h
  simp [innerX, outerY] at hzero

variable [IsDomain K]

/-- Vanishing on both actual affine axes is exactly divisibility by XY. -/
theorem restrictBranches_eq_zero_iff (f : K[X][Y]) :
    restrictBranches K f = 0 ↔ innerX K * outerY K ∣ f := by
  constructor
  · intro hf
    have hl : f.coeff 0 = 0 := by
      simpa using congrArg (fun p : branchAlgebra K => p.val.1) hf
    have hr : rightRestriction K f = 0 := by
      simpa using congrArg (fun p : branchAlgebra K => p.val.2) hf
    obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr hl
    have hg : rightRestriction K g = 0 := by
      have hx : (X : K[X]) * rightRestriction K g = 0 := by
        simpa [rightRestriction] using hr
      exact (mul_eq_zero.mp hx).resolve_left Polynomial.X_ne_zero
    have hdiv : C (X : K[X]) ∣ g := by
      apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
      intro i
      apply Polynomial.X_dvd_iff.mpr
      have hi := congrArg (fun p : K[X] => p.coeff i) hg
      simpa using hi
    obtain ⟨h, rfl⟩ := hdiv
    refine ⟨h, ?_⟩
    simp only [innerX, outerY]
    ring
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · change leftRestriction K ((innerX K * outerY K) * g) = 0
      rw [map_mul, map_mul, leftRestriction_outerY, mul_zero, zero_mul]
    · change rightRestriction K ((innerX K * outerY K) * g) = 0
      rw [map_mul, map_mul, rightRestriction_innerX, zero_mul, zero_mul]

theorem ker_restrictBranches : RingHom.ker (restrictBranches K).toRingHom = nodeIdeal K := by
  ext f
  change restrictBranches K f = 0 ↔ f ∈ nodeIdeal K
  rw [restrictBranches_eq_zero_iff, nodeIdeal, Ideal.mem_span_singleton]

end WP.Geometry.NodeAlgebra
