import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeDescend

/-! Normalize the ordered exceptional line at the mark and both residual branches. -/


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

theorem order {m : k ⟶ Z} (hm : m ≫ c = s) (j : L ⟶ Z)
    (H : IsPullback j π c s) (i : X ⟶ Z) [Mono i] (h : m o ∉ Set.range i)
    (a : Bool ≃ Branches (i ≫ c) s) :
    ∃ e : T ≅ L, e.hom ≫ π = p ∧ d₀ ≫ e.hom ≫ j = m ∧
      (a false).val ≫ i = d₁ ≫ e.hom ≫ j ∧ (a true).val ≫ i = d₂ ≫ e.hom ≫ j := by
  let u := H.lift m (𝟙 _) (hm.trans (Category.id_comp _).symm)
  have hu : u ≫ j = m := H.lift_fst _ _ _
  have hv : u ≫ π = 𝟙 _ := H.lift_snd _ _ _
  let b (t : Bool) := H.lift ((a t).val ≫ i) (𝟙 _)
    ((Category.assoc _ _ _).trans ((a t).property.trans (Category.id_comp _).symm))
  have hb (t : Bool) : b t ≫ j = (a t).val ≫ i := H.lift_fst _ _ _
  have ht (t : Bool) : b t ≫ π = 𝟙 _ := H.lift_snd _ _ _
  have hn (t : Bool) : u ≠ b t := by
    intro he
    have hm' : (a t).val ≫ i = m := (hb _).symm.trans (he ▸ hu)
    exact h ⟨(a t).val o, congrArg (fun f : k ⟶ Z => f o) hm'⟩
  have hne : b false ≠ b true := by
    intro he
    apply Bool.false_ne_true
    apply a.injective
    apply Subtype.ext
    apply (cancel_mono i).mp
    rw [← hb, ← hb, he]
  obtain ⟨e, he, he₀, he₁, he₂⟩ := Tail.ordered_points (𝟙 k) u (b false) (b true)
    hv (ht false) (ht true) (hn false) (hn true) hne
  refine ⟨e, he, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) he₀).trans hu)
  · exact (hb false).symm.trans
      ((congrArg (· ≫ j) he₁.symm).trans (Category.assoc _ _ _))
  exact (hb true).symm.trans ((congrArg (· ≫ j) he₂.symm).trans (Category.assoc _ _ _))

theorem realize [IsNoetherian Z] [IsReduced Z] [IsClosedImmersion s]
    {g : ℕ} (hZ : PrestableFieldFibre (c ≫ q) g)
    {m : k ⟶ Z} (hm : m ≫ c = s) (hs : s ≫ q = 𝟙 _) (hx : SmoothAt (c ≫ q) (m o))
    (j : L ⟶ Z) (H : IsPullback j π c s)
    (a : Bool ≃ Branches (otherComponentsι (Set.range j) ≫ c) s) :
    Nonempty (Presentation (otherComponentsι (Set.range j) ≫ c) s a c m) := by
  have : IsClosedImmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsIntegral L := ProjectiveLineGeometry.projectiveLine_integral ℂ
  have ht := line_component j hZ.dimension (nontrivial_line j)
  let i := otherComponentsι (Set.range j)
  have h : m o ∉ Set.range i := by
    have := actualSmoothAt_stalk_isDomain _ _ hx
    unfold i
    rw [range_otherComponentsι]
    rintro ⟨A, hA, hne, ha⟩
    have hw : c (m o) ∈ Set.range s := ⟨o, congrArg (fun f : k ⟶ Y => f o) hm.symm⟩
    exact hne (actual_uniqueComponent_of_integralStalk _ _ _ hA ht ha ((fibre_range H _).mp hw))
  obtain ⟨e, he, h₀, h₁, h₂⟩ := order hm j H i h a
  have hb : IsPullback e.hom p π (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  have hJ := hb.paste_horiz H
  rw [Category.id_comp] at hJ
  refine ⟨⟨i, e.hom ≫ j, rfl, hJ, h₀, h₁, h₂, ?_⟩⟩
  intro W u v hl hr
  let l (t : Bool) : k ⟶ T := if t then d₂ else d₁
  let d (t : Bool) := l t ≫ e.hom
  have hd (t : Bool) : (a t).val ≫ i = d t ≫ j := by
    unfold d
    rw [Category.assoc]
    cases t
    · exact h₁
    exact h₂
  have hu (t : Bool) : (a t).val ≫ u = d t ≫ e.inv ≫ v := by
    unfold d
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    cases t
    · exact hl
    exact hr
  obtain ⟨w, ⟨hw, hw'⟩, hw''⟩ := descend hZ j ht H.w hs a d hd u (e.inv ≫ v) hu
  refine ⟨w, ⟨hw, ?_⟩, ?_⟩
  · rw [Category.assoc, hw', Iso.hom_inv_id_assoc]
  rintro t ⟨ht₁, ht₂⟩
  exact hw'' t ⟨ht₁, (cancel_epi e.hom).mp
    (by rw [← Category.assoc, ht₂, Iso.hom_inv_id_assoc])⟩

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
