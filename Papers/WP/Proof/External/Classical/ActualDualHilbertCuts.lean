import Papers.WP.Proof.External.Classical.ActualIndependentPencilScales

/-! A fixed pair of inverse line bundles, one Hilbert expansion, and
independently chosen positive multiples of the mixed directions. -/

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


variable [IsProper q] [IsIntegral W] [CharZero K] [IsAlgClosed K] [Uncountable K]

theorem DualHilbert.cofinal_cuts (h : DualHilbert q L M J x y d)
    (ht : J d = a • I) (ha : a ≠ 0) (hy : I (y ^ d) ≠ 0)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hW : topologicalKrullDim W ≤ ↑d)
    (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k :=
  (h.primitive hm).cofinal_cuts ht ha hy hm.dual hl hm (h.vanish hm) hW
    (synchronize_rays hl hm g hg)

end Bivariate
end WP.NefFoundations
