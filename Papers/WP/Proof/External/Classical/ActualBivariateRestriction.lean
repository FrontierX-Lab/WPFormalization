import Papers.WP.Proof.External.Classical.ActualBivariateDegreePairing

/-! Two shifted mixed numbers suffice for each divisor restriction. -/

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

/-- The first direction contributes the coefficient m, the second one
contributes one. Only scalar mixed degrees occur in the formula. -/
def Degrees.restriction (D : Degrees q) (L : W.Modules) (m a : ℕ) : Prop :=
  ∀ {T U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T) [IsClosedImmersion t] [IsClosedImmersion i],
    CartierEquations i → Nonempty ((Scheme.Modules.pullback t).obj L ≅ ideal i) →
    ∀ b c : ℕ, D.value (i ≫ t) b c =
      (a : ℝ) * ((m : ℝ) * D.value t (b + 1) c + D.value t b (c + 1))

theorem Degrees.restriction.represents {D : Degrees q} {m a : ℕ}
    (h : D.restriction L m a) :
    D.pairing.represents L ((a : ℝ) • ((m : ℝ) • X₁ + X₂)) := by
  intro T U t i ht hi hc he z
  let f : R₂ →ₗ[ℝ] R₂ := LinearMap.mulLeft ℝ ((a : ℝ) • ((m : ℝ) • X₁ + X₂))
  have hh : D.pairing.integral (i ≫ t) = (D.pairing.integral t).comp f := by
    apply monomials_ext
    intro b c
    rw [Degrees.pairing_monomial, h t i hc he, LinearMap.comp_apply]
    unfold f
    rw [LinearMap.mulLeft_apply, smul_mul_assoc, add_mul, smul_mul_assoc,
      show X₁ * (X₁ ^ b * X₂ ^ c) = X₁ ^ (b + 1) * X₂ ^ c by ring,
      show X₂ * (X₁ ^ b * X₂ ^ c) = X₁ ^ b * X₂ ^ (c + 1) by ring,
      map_smul, map_add, map_smul, Degrees.pairing_monomial, Degrees.pairing_monomial,
      smul_eq_mul, smul_eq_mul]
  exact DFunLike.congr_fun hh z

/-- Only sufficiently divisible systems along one designated ray are used. -/
def Degrees.ray (D : Degrees q) (m : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∃ L : W.Modules, HasGeneratedCharts q L ∧ D.restriction L m (n * a)

theorem Degrees.ray.generated {D : Degrees q} {m : ℕ} (h : D.ray m) :
    GeneratedRay D.pairing ((m : ℝ) • X₁ + X₂) := by
  obtain ⟨a, ha, hh⟩ := h
  apply GeneratedRay.of_eventual ha
  filter_upwards [hh] with n hn
  obtain ⟨L, hl, hd⟩ := hn
  exact ⟨L, hl, hd.represents⟩

end Bivariate
end WP.NefFoundations
