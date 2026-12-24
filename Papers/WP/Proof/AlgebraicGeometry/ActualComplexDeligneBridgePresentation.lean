import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgePoint

/-! Presentation by the retained curve and one ordered trinion. -/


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

structure Presentation (r : X ⟶ Y) (s : k ⟶ Y) (a : Bool ≃ Branches r s)
    (c : Z ⟶ Y) (m : k ⟶ Z) where
  i : X ⟶ Z
  j : T ⟶ Z
  restrict : i ≫ c = r
  square : IsPullback j p c s
  fresh : d₀ ≫ j = m
  left : (a false).val ≫ i = d₁ ≫ j
  right : (a true).val ≫ i = d₂ ≫ j
  descend : ∀ {W : Scheme.{0}} (u : X ⟶ W) (v : T ⟶ W),
    (a false).val ≫ u = d₁ ≫ v → (a true).val ≫ u = d₂ ≫ v →
    ∃! w : Z ⟶ W, i ≫ w = u ∧ j ≫ w = v

variable {a : Bool ≃ Branches r s} {m : k ⟶ Z} {c' : E ⟶ Y} {m' : k ⟶ E}

namespace Presentation

variable (I : Presentation r s a c m) (J : Presentation r s a c' m')

theorem ext {W : Scheme.{0}} {u v : Z ⟶ W} (hi : I.i ≫ u = I.i ≫ v)
    (hj : I.j ≫ u = I.j ≫ v) : u = v := by
  have hl : (a false).val ≫ I.i ≫ v = d₁ ≫ I.j ≫ v := by
    rw [← Category.assoc, I.left, Category.assoc]
  have hr : (a true).val ≫ I.i ≫ v = d₂ ≫ I.j ≫ v := by
    rw [← Category.assoc, I.right, Category.assoc]
  exact (I.descend _ _ hl hr).unique ⟨hi, hj⟩ ⟨rfl, rfl⟩

include I J in
theorem iso : ∃ f : Z ≅ E, f.hom ≫ c' = c ∧ m ≫ f.hom = m' := by
  obtain ⟨f, ⟨hfi, hfj⟩, _⟩ := I.descend J.i J.j J.left J.right
  obtain ⟨g, ⟨hgi, hgj⟩, _⟩ := J.descend I.i I.j I.left I.right
  have hfg : f ≫ g = 𝟙 _ := by
    apply I.ext
    · rw [← Category.assoc, hfi, hgi, Category.comp_id]
    rw [← Category.assoc, hfj, hgj, Category.comp_id]
  have hgf : g ≫ f = 𝟙 _ := by
    apply J.ext
    · rw [← Category.assoc, hgi, hfi, Category.comp_id]
    rw [← Category.assoc, hgj, hfj, Category.comp_id]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_, ?_⟩
  · change f ≫ c' = c
    apply I.ext
    · rw [← Category.assoc, hfi, I.restrict, J.restrict]
    rw [← Category.assoc, hfj, I.square.w, J.square.w]
  change m ≫ f = m'
  rw [← I.fresh, Category.assoc, hfj, J.fresh]

include I in
theorem transfer {W : Scheme.{0}} {t : W ⟶ Y} {b : Bool ≃ Branches t s}
    (e : W ≅ X) (he : e.hom ≫ r = t) (ha : ∀ u, (b u).val ≫ e.hom = (a u).val) :
    Nonempty (Presentation t s b c m) := by
  refine ⟨⟨e.hom ≫ I.i, I.j, ?_, I.square, I.fresh, ?_, ?_, ?_⟩⟩
  · rw [Category.assoc, I.restrict, he]
  · rw [← Category.assoc, ha, I.left]
  · rw [← Category.assoc, ha, I.right]
  intro A u v hl hr
  have h (w : Bool) : (a w).val ≫ e.inv ≫ u = (b w).val ≫ u := by
    rw [← ha, Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨f, ⟨hf, hg⟩, _⟩ := I.descend _ v ((h false).trans hl) ((h true).trans hr)
  refine ⟨f, ⟨?_, hg⟩, ?_⟩
  · rw [Category.assoc, hf, Iso.hom_inv_id_assoc]
  rintro g ⟨hi, hj⟩
  apply I.ext _ (hj.trans hg.symm)
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, hi, hf, Iso.hom_inv_id_assoc]

end Presentation

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
