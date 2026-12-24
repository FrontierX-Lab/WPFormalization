import Papers.WP.Proof.External.Classical.ActualMixedEulerPairing

/-! One pair of generated systems and the top differences of their Euler
table suffice for each row. No representation on a common pairing for
different rows or powers of either line is needed. -/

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

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]

theorem MixedEuler.slice (E : MixedEuler q L M)
    (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    {μ : ℕ → ℝ} {r : ℝ} {d k : ℕ}
    (hcmp : ∀ i, i ≤ d → diff (E.value (𝟙 W)) (d - i) i = r * μ i)
    (hr : r ≠ 0) (hW : topologicalKrullDim W ≤ ↑d)
    (hk : 1 ≤ k) (hd : k < d) (hz : μ k ≠ 0) :
    ScaledInterpolatingCartierSlice K μ k := by
  let F := E.degrees.pairing.integral (𝟙 W)
  have hh (i : ℕ) (hi : i ≤ d) : F (X₁ ^ (d - i) * X₂ ^ i) = r * μ i :=
    (E.monomial (𝟙 W) _ _).trans (hcmp i hi)
  apply transfer_slice (ν := fun i => F (X₁ ^ (d - i) * X₂ ^ i)) hr hd hh
  have hx : E.degrees.pairing.represents L ((1 : ℝ) • X₁) := by
    rw [one_smul]
    exact E.represents_left
  have hy : E.degrees.pairing.represents M ((1 : ℝ) • X₂) := by
    rw [one_smul]
    exact E.represents_right
  have hn : E.degrees.pairing.integral (𝟙 W) = (1 : ℝ) • F := (one_smul ℝ F).symm
  exact scaled_slice_of_generated_systems hl hm hx hy E.represents_trivial
    one_ne_zero hn one_ne_zero hW hk hd (by rw [hh k hd.le]; exact mul_ne_zero hr hz)

end Bivariate
end WP.NefFoundations
