import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionSmoothTest
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalUniversalExtraMark

/-! The smooth parameter determined by an isomorphism after dropping a mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

open FreshMark
local notation "p" => F.prestable.projection
local notation "b" => base F
local notation "q" => pullback.snd p b

variable {T : Scheme.{0}} (G : StableMarkedCurveFamily T g (n + 1))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (u : T ⟶ S)
    (e : actualStableSelectedMarks Fin.castSuccEmb G hG ⟶ cartesianStableFamily F u)

local notation "x" => G.prestable.marks (Fin.last n)
local notation "j" => pullback.fst p u

theorem parameter_map (ground : S ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ w : T ⟶ NodalFreshMark.parameter F,
      w ≫ NodalFreshMark.point F = x ≫ e.iso.hom ≫ j ∧
      w ≫ NodalFreshMark.base F = u := by
  let H := actualStableSelectedMarks Fin.castSuccEmb G hG
  have he : IsPullback (e.iso.hom ≫ j) G.prestable.projection p u :=
    (IsPullback.of_hasPullback p u).of_iso' e.iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (e.hom_over.trans (Category.comp_id _).symm) (by simp) (by simp)
  let C : MarkedChartSpan (u ≫ ground) ground H F T := {
    curve := G.prestable.curve
    projection := G.prestable.projection
    left := 𝟙 _
    right := u
    comm := Category.id_comp _
    toLeft := 𝟙 _
    toRight := e.iso.hom ≫ j
    leftCart := IsPullback.id_horiz _
    rightCart := he
    marks := H.prestable.marks
    section_eq := H.prestable.section_eq
    leftMarks := fun i => (Category.comp_id _).trans (Category.id_comp _).symm
    rightMarks := fun i => by
      rw [← Category.assoc]
      exact (congrArg (· ≫ j) (e.marks i)).trans
        (cartesianMarks_fst _ _ _ F.prestable.section_eq i) }
  refine ⟨MarkedChartSpan.Nodal.newParameter G F hG C, ?_,
    MarkedChartSpan.Nodal.newParameter_base G F hG C⟩
  have hx : MarkedChartSpan.extra G F hG C ≫ 𝟙 _ = 𝟙 _ ≫ x :=
    MarkedChartSpan.extra_left G F hG C
  rw [Category.comp_id, Category.id_comp] at hx
  rw [MarkedChartSpan.Nodal.newParameter_point, hx]

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
