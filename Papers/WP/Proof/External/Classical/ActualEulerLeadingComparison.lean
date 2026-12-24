import Papers.WP.Proof.External.Classical.ActualEulerLeadingPower

/-! The lower-degree terms and the origin of the polynomial may depend
on the ambient twist. Only the leading homogeneous term is prescribed. -/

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

theorem leading_term (J : ℕ → A →ₗ[ℝ] ℝ) (z x y : A) {d b c : ℕ} (he : b + c = d) :
    diff (∑ i ∈ Finset.range (d + 1), powerTable (J i) z x y i) b c =
      (d.factorial : ℝ) * J d (x ^ b * y ^ c) := by
  rw [diff_sum, Finset.sum_range_succ]
  have hz : (∑ i ∈ Finset.range d, diff (powerTable (J i) z x y i) b c) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [diff_power _ _ _ _ he i hi.le, ite_eq_right hi.ne]
  rw [hz, zero_add, diff_power _ _ _ _ he d le_rfl, ite_eq_left rfl]

open Filter

/-- A finite triangular test for the Hilbert polynomial of one pair of systems.
The leading coefficient is relative to the prescribed intersection functional. -/
def LeadingHilbert (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules)
    (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) (a : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ (z : A) (J : ℕ → A →ₗ[ℝ] ℝ), J d = a • I ∧
    ∀ b c : ℕ, b + c ≤ d → ranks q P L M n b c =
      ∑ i ∈ Finset.range (d + 1), J i ((z - b • x - c • y) ^ i)

theorem LeadingHilbert.compare {P : W.Modules} {I : A →ₗ[ℝ] ℝ} {x y : A} {a : ℝ} {d : ℕ}
    (h : LeadingHilbert q P L M I x y d a) (i : ℕ) (hi : i ≤ d) :
    ∀ᶠ n : ℕ in atTop, diff (ranks q P L M n) (d - i) i =
      ((d.factorial : ℝ) * a) * I (x ^ (d - i) * y ^ i) := by
  filter_upwards [h] with n hn
  obtain ⟨z, J, hj, ht⟩ := hn
  let f := ∑ j ∈ Finset.range (d + 1), powerTable (J j) z x y j
  have he : diff (ranks q P L M n) (d - i) i = diff f (d - i) i := by
    apply diff_congr
    intro b c hb hc
    simp only [f, Finset.sum_apply, powerTable]
    exact ht b c (by omega)
  rw [he, show diff f (d - i) i = (d.factorial : ℝ) * J d (x ^ (d - i) * y ^ i)
    from leading_term J z x y (by omega), hj, LinearMap.smul_apply, smul_eq_mul, mul_assoc]

end Bivariate
end WP.NefFoundations
