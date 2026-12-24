import Papers.WP.Proof.External.Classical.ActualAllPositivePencilPowers
import Papers.WP.Proof.External.Classical.ActualInteriorOnePointNef

/-! On an integral proper model only the d+1 leading section volumes
and two-sided generation near the axes are needed. Each finite sample
automatically has some generated tensor power. -/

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
theorem one_point_interior_volumes
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    {P : PsiTheory} (J : IntersectionRealization.{0} P) (g : ℕ)
    (hw : topologicalKrullDim W ≤ ↑(dimension g 1))
    {v : Fin (dimension g 1 + 1) → ℕ} (hv : Function.Injective v)
    (hp : ∀ j, 0 < v j) (ha : a ≠ 0)
    (h : ∀ j, RayVolume q L M (J.classes g 1).integral ((J.classes g 1).psi 0)
      (J.classes g 1).kappa₁ a (dimension g 1) (v j))
    (h₁ : CofinalGeneration q L M) (h₂ : CofinalGeneration q M L) :
    ∃ N : OnePointNefRealization.{0} P g, N.realization = J :=
  one_point_mixed_volumes hl hm J g hw hv hp ha h
    (fun j => all_positive_powers hl hm h₁ h₂ (hp j) Nat.one_pos) h₁ h₂


end GradedSections
end WP.NefFoundations
