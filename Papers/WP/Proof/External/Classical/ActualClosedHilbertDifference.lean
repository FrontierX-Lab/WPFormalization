import Papers.WP.Proof.External.Classical.ActualAmpleClosedSectionLifts

/-! Eventual restriction of sections and ideal Hilbert difference for an actual
integral closed subscheme. No higher cohomology group enters the proof. -/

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


variable {M : W.Modules} [Finite ι] [IsProper q] [IsIntegral T]
    (t : T ⟶ W) [IsClosedImmersion t]

omit [IsProper q] in
theorem generated_double_dual (hg : HasGeneratedCharts q M) :
    HasGeneratedCharts q (lineDual (lineDual M)) := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hg.cover.frames.affine_cover
  let e := (lineDoubleDualIso M O u ho).symm
  intro x
  obtain ⟨V, hx, hv⟩ := hg x
  exact ⟨V, hx, hv.precompose e.hom
    ((SheafOfModules.overFunctor W.ringCatSheaf V).mapIso e) rfl⟩

theorem closed_high_onto (hg : HasGeneratedCharts q (lineDual P)) (hp : HasUnitFrames P)
    (p : ι → (lineDual P ⟶ unit W))
    (h : (sectionSystem q hp p (directUnit t)).ChainCondition) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective
      (nativeMap q ((powerStep P n).map (WP.Geometry.SectionConormal.evaluation t)) 0) :=
  high_onto_of_charts q hp t _ (integral_support_closed t) (closed_lifts t hg) p h

theorem closed_high_difference [CharZero K] [IsAlgClosed K] [Uncountable K]
    [IsIntegral W] {d : ℕ} (hd : topologicalKrullDim W ≤ ↑d)
    (hg : HasGeneratedCharts q M) (p : ι → (lineDual (lineDual M) ⟶ unit W))
    (h : (sectionSystem q hg.cover.frames.dual p (directUnit t)).ChainCondition) :
    ∀ᶠ n : ℕ in Filter.atTop, hilbert q (lineDual M) (directUnit t) n =
      hilbert q (lineDual M) (unit W) n - hilbert q (lineDual M) (ideal t) n :=
  high_difference_of_charts q hg.cover.frames.dual t _ (integral_support_closed t)
    (closed_lifts t (generated_double_dual hg)) p h _ _ (closed_divisor_short t)
    (Filter.Eventually.of_forall (finite_twist_ambient hg hd))

end GradedSections
end WP.NefFoundations
