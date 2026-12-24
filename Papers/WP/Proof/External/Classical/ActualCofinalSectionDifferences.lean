import Papers.WP.Proof.External.Classical.ActualPolarizationPower

/-! Only eventual top differences of actual spaces of sections are needed
for the one-point cofinal surface input. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter

variable {L M A : W.Modules} {d : ℕ} {B : Type} [CommRing B] [Algebra ℝ B]
    {I : B →ₗ[ℝ] ℝ} {x y z : B} {a : ℝ} {J : ℕ → B →ₗ[ℝ] ℝ}

theorem primitive_cofinal_section_cuts
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (h : PrimitiveHilbert q (lineDual A) L M J z x y d)
    (ht : J d = a • I) (ha : a ≠ 0)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hw : topologicalKrullDim W ≤ ↑d) (hp : HasGeneratedCharts q A)
    (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  intro N
  obtain ⟨m, hn, s, hs, h₁, h₂⟩ := synchronize_rays hl hm g hg N
  refine ⟨m, hn, ?_⟩
  intro k hk hd hz
  have h₃ : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have h₄ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  exact scaled_cut_of_three hp h₁ h₂ hw hk hd
    (mul_ne_zero (mul_ne_zero h₃ ha) (pow_ne_zero d h₄)) hz
    (h.ray_difference ht hl hm m s)

end GradedSections
end WP.NefFoundations
