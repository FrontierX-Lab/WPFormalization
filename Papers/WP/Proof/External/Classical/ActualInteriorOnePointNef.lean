import Papers.WP.Proof.External.Classical.ActualInteriorConeCover
import Papers.WP.Proof.External.Classical.ActualCofinalFiniteCuts

/-! The two-sided interior criterion supplies the nef calculus on the
same one-point class ring as the given intersection realization. -/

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

theorem InteriorCuts.inequality (h : InteriorCuts K I x y d) : ConeInequality I x y d := by
  apply cover_interior_cones
  intro N
  obtain ⟨m, hm, h₁⟩ := h N
  have h₂ : CofinalFiniteCuts K I x (x + (m : ℝ) • y) d := h₁
  exact ⟨m, hm, h₂.teissier⟩

theorem one_point_interior {P : PsiTheory} (J : IntersectionRealization.{0} P) (g : ℕ)
    (h : InteriorCuts K (J.classes g 1).integral ((J.classes g 1).psi 0)
      (J.classes g 1).kappa₁ (dimension g 1)) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = J := by
  let D := J.classes g 1
  let C : NefIntersectionCalculus D :=
    { Nef := twoClassCone (D.psi 0) D.kappa₁
      teissier := h.inequality }
  refine ⟨⟨J, C, ?_, ?_⟩, rfl⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp [D]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by simp [D]⟩

include hl hm in
theorem one_point_mixed_volumes
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    {P : PsiTheory} (J : IntersectionRealization.{0} P) (g : ℕ)
    (hw : topologicalKrullDim W ≤ ↑(dimension g 1))
    {v : Fin (dimension g 1 + 1) → ℕ} (hv : Function.Injective v)
    (hp : ∀ j, 0 < v j) (ha : a ≠ 0)
    (h : ∀ j, RayVolume q L M (J.classes g 1).integral ((J.classes g 1).psi 0)
      (J.classes g 1).kappa₁ a (dimension g 1) (v j))
    (hc : ∀ j, ∃ k : ℕ, 0 < k ∧ HasGeneratedCharts q (ray L M (v j) k))
    (h₁ : CofinalGeneration q L M) (h₂ : CofinalGeneration q M L) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = J :=
  one_point_interior J g (interior_cuts hl hm hw hv hp ha h hc h₁ h₂)


end GradedSections
end WP.NefFoundations
