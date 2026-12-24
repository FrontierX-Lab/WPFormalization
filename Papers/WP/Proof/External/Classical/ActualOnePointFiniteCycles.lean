import Papers.WP.Proof.External.Classical.ActualFinitePureCycleTests
import Papers.WP.Proof.External.Classical.ActualInteriorOnePointNef

/-! The same d+1 finite cycles work for every matching one-point
intersection realization. The chosen slopes are 1 through d+1. -/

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



variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

open WP.External

include hl hm in
theorem one_point_cycle_tests
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (g : ℕ) (hw : topologicalKrullDim W ≤ ↑(dimension g 1))
    (h₁ : CofinalGeneration q L M) (h₂ : CofinalGeneration q M L) :
    let d := dimension g 1
    ∃ (s : Fin (d + 1) → ℕ) (C : Fin (d + 1) → SurfacePointCut q),
      (∀ j, 0 < s j ∧ HasGeneratedCharts q (ray L M (j.val + 1) (s j)) ∧
        TwoLineFlag (ray L M (j.val + 1) (s j)) (ray L M (j.val + 1) (s j)) d 0 (C j).i) ∧
      ∀ {P : PsiTheory} (J : IntersectionRealization.{0} P) (a : ℝ), a ≠ 0 →
        (∀ j, (actualProperCycleDegree q (C j).cycle : ℝ) =
          (s j : ℝ) ^ d * a * (J.classes g 1).integral
            ((((j.val + 1 : ℕ) : ℝ) • (J.classes g 1).psi 0 + (J.classes g 1).kappa₁) ^ d)) →
        ∃ N : OnePointNefRealization.{0} P g, N.realization = J := by
  have hv : Function.Injective (fun j : Fin (dimension g 1 + 1) => j.val + 1) :=
    fun _ _ h => Fin.ext (Nat.succ.inj h)
  obtain ⟨s, C, hc, ht⟩ := finite_cycle_tests hl hm hw hv (fun _ => Nat.succ_pos _) h₁ h₂
  refine ⟨s, C, hc, ?_⟩
  intro P J a ha he
  exact one_point_interior J g (ht (J.classes g 1).integral ((J.classes g 1).psi 0)
    (J.classes g 1).kappa₁ a ha he)


end GradedSections
end WP.NefFoundations
