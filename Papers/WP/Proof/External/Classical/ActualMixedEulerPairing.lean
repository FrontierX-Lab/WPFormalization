import Papers.WP.Proof.External.Classical.ActualMixedEulerDifferences

/-! Difference operators turn Euler restriction sequences into degree
restriction identities on the entire polynomial ring. -/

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

/-- Euler tables for closed test schemes, indexed by the two negative twists. -/
structure MixedEuler (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules) where
  value : ∀ {T : Scheme.{0}}, (T ⟶ W) → ℕ → ℕ → ℝ
  length : ∀ {T : Scheme.{0}} (t : T ⟶ W) [IsClosedImmersion t] [IsFinite (t ≫ q)],
    value t 0 0 = ((t ≫ q).finrank default : ℝ)
  trivial : ∀ {T : Scheme.{0}} (t : T ⟶ W) [IsClosedImmersion t] [IsEmpty T], value t = 0
  left : ∀ {T U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T)
    [IsClosedImmersion t] [IsClosedImmersion i], CartierEquations i →
    Nonempty ((Scheme.Modules.pullback t).obj L ≅ ideal i) → value (i ≫ t) = stepX (value t)
  right : ∀ {T U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T)
    [IsClosedImmersion t] [IsClosedImmersion i], CartierEquations i →
    Nonempty ((Scheme.Modules.pullback t).obj M ≅ ideal i) → value (i ≫ t) = stepY (value t)

namespace MixedEuler

variable (E : MixedEuler q L M)

def degrees : Degrees q where
  value t := diff (E.value t)
  length t _ _ := E.length t

theorem monomial (t : T ⟶ W) (b c : ℕ) :
    E.degrees.pairing.integral t (X₁ ^ b * X₂ ^ c) = diff (E.value t) b c :=
  E.degrees.pairing_monomial _ _ _

theorem represents_left : E.degrees.pairing.represents L X₁ := by
  intro T U t i ht hi hc he z
  have hh : E.degrees.pairing.integral (i ≫ t) =
      (E.degrees.pairing.integral t).comp (LinearMap.mulLeft ℝ X₁) := by
    apply monomials_ext
    intro b c
    rw [E.monomial, E.left t i hc he, diff_stepX, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, show X₁ * (X₁ ^ b * X₂ ^ c) = X₁ ^ (b + 1) * X₂ ^ c by ring,
      E.monomial]
  exact DFunLike.congr_fun hh z

theorem represents_right : E.degrees.pairing.represents M X₂ := by
  intro T U t i ht hi hc he z
  have hh : E.degrees.pairing.integral (i ≫ t) =
      (E.degrees.pairing.integral t).comp (LinearMap.mulLeft ℝ X₂) := by
    apply monomials_ext
    intro b c
    rw [E.monomial, E.right t i hc he, diff_stepY, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, show X₂ * (X₁ ^ b * X₂ ^ c) = X₁ ^ b * X₂ ^ (c + 1) by ring,
      E.monomial]
  exact DFunLike.congr_fun hh z

theorem represents_trivial [IsProper q] : E.degrees.pairing.represents (unit W) 0 := by
  intro T U t i ht hi _ he z
  let _ : IsEmpty U := empty_of_unit_ideal (t ≫ q) i
    ((unitPullbackIso t).symm ≪≫ he.some)
  have hh : E.degrees.pairing.integral (i ≫ t) = 0 := by
    apply monomials_ext
    intro b c
    rw [E.monomial, E.trivial (i ≫ t), diff_zero, LinearMap.zero_apply]
  rw [hh, LinearMap.zero_apply, zero_mul, map_zero]

end MixedEuler
end Bivariate
end WP.NefFoundations
