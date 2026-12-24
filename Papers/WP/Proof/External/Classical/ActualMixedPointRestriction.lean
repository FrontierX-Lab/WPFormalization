import Papers.WP.Proof.External.Classical.ActualMixedChartHomogenization

/-! Eventual restriction to any finite subscheme contained in one
generating chart, including nonreduced complete intersections. -/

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


variable {L M : W.Modules}

theorem point_grid_iso (C : SurfacePointCut q) (hl : HasUnitFrames L)
    (hm : HasUnitFrames M) (b c : ℕ) :
    Nonempty ((grid L M b c).obj (pointSheaf C) ≅ pointSheaf C) := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hl.affine_cover
  obtain ⟨A, ha, _, ⟨v⟩⟩ := hm.affine_cover
  exact ⟨(powerStep L b).mapIso (powerStep_point M A ha v C c).some ≪≫
    (powerStep_point L O ho u C b).some⟩

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsIntegral W] [IsProper q]

theorem point_grid_onto (hp : HasUnitFrames P) (hl : HasGeneratedCharts q L)
    (hm : HasGeneratedCharts q M) (C : SurfacePointCut q)
    [Nonempty U] (hU : GeneratedInverseChart q (lineDual P) U)
    (hc : Set.range C.i ⊆ (U : Set W)) (b c : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective (nativeMap q ((powerStep P n).map
      ((grid L M b c).map (WP.Geometry.SectionConormal.evaluation C.i))) 0) := by
  let _ := C.closed
  obtain ⟨hu, p, e, he, hg⟩ := hU
  let a : Unit → (lineDual P ⟶ unit W) := fun _ => p
  have hr := section_chain_finite hp a C () e he hc
  have h := section_chain_iso hp a (point_grid_iso C hl.cover.frames hm.cover.frames b c).some hr
  have h₁ := chart_full_unit q e p he (generated_lift_chart e p he hg)
  have ht := (homogeneous_grid hl hm hp h₁ b c).local_lifts _
    (affine_grid_onto hl.cover.frames hm.cover.frames hu C.i b c)
  have hd := ((detects_contained C.i hc).twist M c).twist L b
  exact section_high_onto hp a _ h (fun i => chart_clears q e hp a i he _ hd ht)

end GradedSections
end WP.NefFoundations
