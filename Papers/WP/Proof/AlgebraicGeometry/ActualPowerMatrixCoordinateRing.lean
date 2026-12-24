import Mathlib.RingTheory.FinitePresentation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.MvPolynomial.Eval

/-! The affine scheme of two-sided inverse matrices on two chosen
finite bases. Its coefficient ring works also for different ranks
and for the zero test algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R : Type) [CommRing R] (r s : ℕ)

private abbrev Vars := (Fin s × Fin r) ⊕ (Fin r × Fin s)
private abbrev Eqns := (Fin s × Fin s) ⊕ (Fin r × Fin r)
private abbrev P := MvPolynomial (Vars r s) R

private def forward {T : Type} (x : Vars r s → T) : Matrix (Fin s) (Fin r) T :=
  Matrix.of fun i j => x (.inl (i, j))

private def backward {T : Type} (x : Vars r s → T) : Matrix (Fin r) (Fin s) T :=
  Matrix.of fun i j => x (.inr (i, j))

private def relation {T : Type} [CommRing T] (x : Vars r s → T) : Eqns r s → T
  | .inl (i, j) => (forward r s x * backward r s x - 1 : Matrix (Fin s) (Fin s) T) i j
  | .inr (i, j) => (backward r s x * forward r s x - 1 : Matrix (Fin r) (Fin r) T) i j

private def relations : Ideal (P R r s) :=
  Ideal.span (Set.range (relation r s (X : Vars r s → P R r s)))

/-- Coordinate ring for the two matrices of an isomorphism and its inverse. -/
abbrev actualPowerMatrixCoordinateRing := P R r s ⧸ relations R r s

/-- The equations for the two inverse identities are finite over any ground. -/
theorem actualPowerMatrixCoordinateRing_finitePresentation :
    Algebra.FinitePresentation R (actualPowerMatrixCoordinateRing R r s) := by
  apply Algebra.FinitePresentation.quotient
  exact Submodule.fg_def.mpr ⟨_, Set.finite_range (relation r s (X : Vars r s → P R r s)), rfl⟩

variable {T : Type} [CommRing T] [Algebra R T]

private theorem mapped_relation (f : P R r s →ₐ[R] T) (i : Eqns r s) :
    f (relation r s X i) = relation r s (fun j => f (X j)) i := by
  rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;> by_cases h : i = j <;>
    simp [relation, forward, backward, Matrix.mul_apply, h]

private theorem solution (x : Vars r s → T) :
    (∀ i, relation r s x i = 0) ↔
      forward r s x * backward r s x = 1 ∧ backward r s x * forward r s x = 1 := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (Matrix.ext fun i j => h (.inl (i, j))),
      sub_eq_zero.mp (Matrix.ext fun i j => h (.inr (i, j)))⟩
  · rintro ⟨h₁, h₂⟩ (⟨i, j⟩ | ⟨i, j⟩)
    · simp [relation, h₁]
    · simp [relation, h₂]

private abbrev coord (f : actualPowerMatrixCoordinateRing R r s →ₐ[R] T) (i : Vars r s) :=
  f (Ideal.Quotient.mkₐ R (relations R r s) (X i))

private theorem coordinateSolution (f : actualPowerMatrixCoordinateRing R r s →ₐ[R] T) :
    ∀ i, relation r s (coord R r s f) i = 0 := by
  intro i
  let q := Ideal.Quotient.mkₐ R (relations R r s)
  have h : q (relation r s X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  exact (mapped_relation R r s (f.comp q) i).symm.trans ((congrArg f h).trans (map_zero f))

private theorem vanishes (x : Vars r s → T) (hx : ∀ i, relation r s x i = 0) :
    ∀ y ∈ relations R r s, aeval x y = 0 := by
  let f : P R r s →ₐ[R] T := aeval x
  have h : relations R r s ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f (relation r s X i) = 0
    rw [mapped_relation]
    simpa only [f, aeval_X] using hx i
  exact fun _ hy => h hy

/-- Test-algebra points of the coordinate ring are precisely pairs
of matrices satisfying the two inverse identities. -/
def actualPowerMatrixCoordinateRing_points :
    (actualPowerMatrixCoordinateRing R r s →ₐ[R] T) ≃
      {p : Matrix (Fin s) (Fin r) T × Matrix (Fin r) (Fin s) T //
        p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} where
  toFun f :=
    ⟨(forward r s (coord R r s f), backward r s (coord R r s f)),
      (solution r s _).mp (coordinateSolution R r s f)⟩
  invFun p := by
    let x : Vars r s → T := Sum.elim (fun i => p.val.1 i.1 i.2) (fun i => p.val.2 i.1 i.2)
    exact Ideal.Quotient.liftₐ _ (aeval x) (vanishes R r s x ((solution r s x).mpr p.property))
  left_inv f := by
    apply Ideal.Quotient.algHom_ext R
    rw [Ideal.Quotient.liftₐ_comp]
    apply MvPolynomial.algHom_ext
    rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rw [aeval_X] <;> rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Matrix.ext <;> intro i j <;>
      simp [forward, backward, coord, Ideal.Quotient.mkₐ_eq_mk]

end WP.AlgebraicGeometry.MarkedCurves
