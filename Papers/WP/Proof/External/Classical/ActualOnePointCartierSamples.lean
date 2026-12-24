import Papers.WP.Proof.External.Classical.ActualInteriorCartierSamples
import Papers.WP.Proof.External.Classical.ActualOnePointFromInteriorVolumes

/-! A second input to the same one-point calculus. It uses the
single-divisor restriction formula for just d+1 representatives and a
common finite transfer on their top powers. No rank limit is assumed. -/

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
theorem one_point_cartier_samples
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    {P : PsiTheory} (J : IntersectionRealization.{0} P) (g : ℕ)
    (D : CartierPairing (J.classes g 1).Carrier q)
    (hw : topologicalKrullDim W ≤ ↑(dimension g 1))
    {v : Fin (dimension g 1 + 1) → ℕ} (hv : Function.Injective v)
    (hp : ∀ j, 0 < v j) (ha : a ≠ 0)
    (h : ∀ j, ∃ k : ℕ, 0 < k ∧ HasGeneratedCharts q (ray L M (v j) k) ∧
      D.represents (ray L M (v j) k)
        ((k : ℝ) • ((v j : ℝ) • (J.classes g 1).psi 0 + (J.classes g 1).kappa₁)))
    (ht : ∀ j,
      let z := (v j : ℝ) • (J.classes g 1).psi 0 + (J.classes g 1).kappa₁
      D.integral (𝟙 W) (z ^ dimension g 1) = a * (J.classes g 1).integral (z ^ dimension g 1))
    (h₁ : CofinalGeneration q L M) (h₂ : CofinalGeneration q M L) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = J := by
  refine one_point_interior J g (interior_pure_cuts hl hm hw hv hp ha ?_ h₁ h₂)
  intro j
  obtain ⟨k, hk, hg, hr⟩ := h j
  exact sample_of_cartier hw hk hg hr (ht j)


end GradedSections
end WP.NefFoundations
