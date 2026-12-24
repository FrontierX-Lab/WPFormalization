import Papers.WP.Proof.External.Classical.ActualDualTwistCancellation

/-! The common twist is the dual of the second inverse line. One
univariate function of positive twists is used for each fixed negative power. -/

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

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {I : A →ₗ[ℝ] ℝ} {x y z : A} {a : ℝ} {J : ℕ → A →ₗ[ℝ] ℝ}


def DualHilbert (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules)
    (J : ℕ → A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∀ b : ℕ, ∀ᶠ n : ℕ in atTop,
    hilbert q (lineDual M) ((powerStep L b).obj (unit W)) n =
      (∑ i ∈ Finset.range (d + 1), J i ((n • y - b • x) ^ i)) ∧
    ∀ j : ℕ, j < d → Subsingleton (actualNativeAffineModuleCohomology q
      ((powerStep (lineDual M) n).obj ((powerStep L b).obj (unit W))) (j + 1))

theorem DualHilbert.primitive (h : DualHilbert q L M J x y d) (hm : HasUnitFrames M) :
    PrimitiveHilbert q (lineDual M) L M J y x y d := by
  intro b c
  filter_upwards [eventually_shift (h b) c] with n hn
  obtain ⟨hc, ht, _⟩ := hn
  have he : n • y - b • x - c • y = (n - c) • y - b • x := by
    have ha : n • y = (n - c) • y + c • y := by rw [← add_smul, Nat.sub_add_cancel hc]
    rw [ha]
    abel
  have hu := (globalIso q (dual_grid hm L hc b).some).finrank_eq
  rw [he]
  exact (congrArg (Nat.cast : ℕ → ℝ) hu).trans ht

theorem DualHilbert.vanish (h : DualHilbert q L M J x y d) (hm : HasUnitFrames M) :
    PrimitiveVanish q (lineDual M) L M d := by
  intro b c
  filter_upwards [eventually_shift (h b) c] with n hn
  obtain ⟨hc, _, hv⟩ := hn
  exact fun j hj => vanish_iso q (dual_grid hm L hc b).some.symm _ (hv j hj)

end Bivariate
end WP.NefFoundations
