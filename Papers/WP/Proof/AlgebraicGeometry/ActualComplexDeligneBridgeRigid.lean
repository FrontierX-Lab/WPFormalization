import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgePresentation

/-! A marked automorphism over the old curve fixes both attachments and the trinion. -/


noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open Clutch.Contract WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite
open SepTree.Cutting

local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

namespace Bridge

variable {Y X Z E : Scheme.{0}} {q : Y ⟶ k} {s : k ⟶ Y} {r : X ⟶ Y} {c : Z ⟶ Y}

open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
local notation "L" => projectiveLine ℂ
local notation "π" => lineStructureMorphism ℂ
local notation "D" => Tail.model
local notation "T" => Tail.model.prestable.curve
local notation "p" => Tail.model.prestable.projection
local notation "d₀" => Tail.model.prestable.marks 0
local notation "d₁" => Tail.model.prestable.marks 1
local notation "d₂" => Tail.model.prestable.marks 2

variable {a : Bool ≃ Branches r s} {m : k ⟶ Z}
    (I : Presentation r s a c m)

namespace Presentation

include I in
theorem on_line [IsClosedImmersion s] (f : Z ≅ Z) (hc : f.hom ≫ c = c) :
    ∃ e : T ≅ T, e.hom ≫ I.j = I.j ≫ f.hom ∧ e.hom ≫ p = p := by
  have : IsClosedImmersion I.j := MorphismProperty.of_isPullback I.square.flip inferInstance
  have hc' : f.inv ≫ c = c := by
    apply (cancel_epi f.hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, hc]
  let u := I.square.lift (I.j ≫ f.hom) p (by rw [Category.assoc, hc, I.square.w])
  let v := I.square.lift (I.j ≫ f.inv) p (by rw [Category.assoc, hc', I.square.w])
  have hu : u ≫ I.j = I.j ≫ f.hom := I.square.lift_fst _ _ _
  have hv : v ≫ I.j = I.j ≫ f.inv := I.square.lift_fst _ _ _
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono I.j).mp
    rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono I.j).mp
    rw [Category.assoc, hu, ← Category.assoc, hv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  exact ⟨⟨u, v, huv, hvu⟩, hu, I.square.lift_snd _ _ _⟩

include I in
theorem aut [IsClosedImmersion s] [IsReduced X] [IsSeparated c] (hr : General r s)
    (h : Away c s) (f : Z ≅ Z) (hc : f.hom ≫ c = c) (hm : m ≫ f.hom = m) :
    f.hom = 𝟙 _ := by
  have : IsClosedImmersion I.j := MorphismProperty.of_isPullback I.square.flip inferInstance
  have hi : I.i ≫ f.hom = I.i := cancel_away h _ _
    (by rw [Category.assoc, hc, I.restrict]) I.restrict hr.dense
  apply I.ext
  · rw [hi, Category.comp_id]
  obtain ⟨e, he, hp⟩ := I.on_line f hc
  have hb : ∀ t, Tail.model.prestable.marks t ≫ e.hom = Tail.model.prestable.marks t := by
    intro t
    apply (cancel_mono I.j).mp
    rw [Category.assoc, he, ← Category.assoc]
    fin_cases t
    · exact (congrArg (· ≫ f.hom) I.fresh).trans (hm.trans I.fresh.symm)
    · change (d₁ ≫ I.j) ≫ f.hom = d₁ ≫ I.j
      rw [← I.left, Category.assoc, hi]
    change (d₂ ≫ I.j) ≫ f.hom = d₂ ≫ I.j
    rw [← I.right, Category.assoc, hi]
  let l : D ⟶ D := ⟨e, hp, hb⟩
  let z := actualStableTrinionLocallyNoetherian_isTerminal (𝟙 k)
  have hl : l = 𝟙 _ := (cancel_mono (z.from D)).mp (z.hom_ext _ _)
  have he' : e.hom = 𝟙 _ := congrArg (fun w : D ⟶ D => w.iso.hom) hl
  rw [← he, he', Category.id_comp, Category.comp_id]

end Presentation

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
