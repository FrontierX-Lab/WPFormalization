import Papers.WP.Proof.External.Classical.ActualCofinalRayPairings

/-! Mixed degrees on closed subschemes extend linearly to a Cartier pairing
on two variables. No class ring for the ambient scheme is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

/-- A list of ordinary mixed degrees on each test scheme. The only specified
zero-dimensional normalization is the length of the finite scheme. -/
structure Degrees (q : W ⟶ Spec (CommRingCat.of K)) where
  value : ∀ {T : Scheme.{0}}, (T ⟶ W) → ℕ → ℕ → ℝ
  length : ∀ {T : Scheme.{0}} (t : T ⟶ W) [IsClosedImmersion t] [IsFinite (t ≫ q)],
    value t 0 0 = ((t ≫ q).finrank default : ℝ)

/-- Extend a table of mixed degrees by the monomial basis. -/
def linear (u : ℕ → ℕ → ℝ) : R₂ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials Bool ℝ).constr ℝ fun i => u (i false) (i true)

theorem linear_monomial (u : ℕ → ℕ → ℝ) (m n : ℕ) :
    linear u (X₁ ^ m * X₂ ^ n) = u m n := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]
  let b := MvPolynomial.basisMonomials Bool ℝ
  change linear u (b (Finsupp.single false m + Finsupp.single true n)) = _
  rw [linear, Module.Basis.constr_basis]
  simp

theorem monomials_ext {f g : R₂ →ₗ[ℝ] ℝ}
    (h : ∀ m n : ℕ, f (X₁ ^ m * X₂ ^ n) = g (X₁ ^ m * X₂ ^ n)) : f = g := by
  apply (MvPolynomial.basisMonomials Bool ℝ).ext
  intro i
  have he : X₁ ^ i false * X₂ ^ i true = MvPolynomial.basisMonomials Bool ℝ i := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coe_basisMonomials]
    have hi : Finsupp.single false (i false) + Finsupp.single true (i true) = i := by
      ext b
      cases b <;> simp
    rw [hi]
  rw [← he, h]

def Degrees.pairing (D : Degrees q) : CartierPairing R₂ q where
  integral t := linear (D.value t)
  unit t _ _ := by simpa using (linear_monomial (D.value t) 0 0).trans (D.length t)

theorem Degrees.pairing_monomial (D : Degrees q) (t : T ⟶ W) (m n : ℕ) :
    D.pairing.integral t (X₁ ^ m * X₂ ^ n) = D.value t m n :=
  linear_monomial _ _ _

end Bivariate
end WP.NefFoundations
