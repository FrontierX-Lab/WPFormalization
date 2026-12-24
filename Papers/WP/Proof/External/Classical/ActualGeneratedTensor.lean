import Papers.WP.Proof.External.Classical.ActualGeneratedOverlap

/-! Tensor two generated inverse lines on a separated scheme. The
charts for the two inputs may be entirely different. -/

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
open scoped Topology

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
variable {V : W.Opens}

include q in
theorem adjoin_overlap [IsSeparated q] (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (G : F.over (U ⊓ V) ≅ (unit W).over (U ⊓ V))
    (h₁ : letI := (affineGroundConstants q (U ⊓ V)).hom.toAlgebra
          ∀ x, W.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op x ∈
            Algebra.adjoin K (Set.range (inverseChartRatio G)))
    (h₂ : letI := (affineGroundConstants q (U ⊓ V)).hom.toAlgebra
          ∀ x, W.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op x ∈
            Algebra.adjoin K (Set.range (inverseChartRatio G))) :
    letI := (affineGroundConstants q (U ⊓ V)).hom.toAlgebra
    Algebra.adjoin K (Set.range (inverseChartRatio G)) = ⊤ := by
  let _ := (affineGroundConstants q (U ⊓ V)).hom.toAlgebra
  let D := Algebra.adjoin K (Set.range (inverseChartRatio G))
  exact top_unique fun z _ => overlap_subring (q := q) hu hv D.toSubring h₁ h₂ z

theorem over_composite {C D E : W.Modules} (s : C ⟶ D) (t : D ⟶ E) (V : W.Opens) :
    (s ≫ t).over V = s.over V ≫ t.over V :=
  (SheafOfModules.overFunctor W.ringCatSheaf V).map_comp s t

theorem generated_overlap [IsSeparated q] (hu : GeneratedInverseChart q L U)
    (hv : GeneratedInverseChart q M V) :
    GeneratedInverseChart q ((lineStep L).obj M) (U ⊓ V) := by
  obtain ⟨hu', s, e, hs, h₁⟩ := hu
  obtain ⟨hv', p, f, hp, h₂⟩ := hv
  let _ : W.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  let E := restrictedFrame W L e i
  let F := restrictedFrame W M f j
  have he : s.over (U ⊓ V) = E.hom := by rw [← restrict_over W s i, hs]; rfl
  have hf : p.over (U ⊓ V) = F.hom := by rw [← restrict_over W p j, hp]; rfl
  let G := tensorOverFrame E F
  refine ⟨hu'.inf hv', sectionContraction s M ≫ p, G, ?_, ?_⟩
  · rw [over_composite, sectionContraction_frame s E M he, hf]
    rfl
  refine adjoin_overlap (q := q) (F := (lineStep L).obj M) hu' hv' G ?_ ?_
  · exact ratio_restrictions (F := (lineStep L).obj M) e q i G h₁ (fun t =>
      ⟨sectionContraction t M ≫ p, tensor_ratio_first E F t p hf⟩)
  · exact ratio_restrictions (F := (lineStep L).obj M) f q j G h₂ (fun t =>
      ⟨sectionContraction s M ≫ t, tensor_ratio_second E F s he t⟩)

theorem generated_tensor [IsSeparated q] (h : HasGeneratedCharts q L)
    (g : HasGeneratedCharts q M) : HasGeneratedCharts q ((lineStep L).obj M) := by
  intro x
  obtain ⟨U, hu, hu'⟩ := h x
  obtain ⟨V, hv, hv'⟩ := g x
  exact ⟨U ⊓ V, ⟨hu, hv⟩, generated_overlap hu' hv'⟩


end GradedSections
end WP.NefFoundations
