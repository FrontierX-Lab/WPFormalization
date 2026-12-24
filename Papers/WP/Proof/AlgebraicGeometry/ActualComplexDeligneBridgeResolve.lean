import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeOrder

/-! Every geometric expansion of a node has an ordered presentation. -/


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

def Resolved (q : Y ⟶ k) (s : k ⟶ Y) (c : Z ⟶ Y) (m : k ⟶ Z) : Prop :=
  ∃ (X : Scheme.{0}) (r : X ⟶ Y), AlgebraicGeometry.IsNoetherian X ∧
    AlgebraicGeometry.IsReduced X ∧ Retained q s r ∧ Nonempty (Bool ≃ Branches r s) ∧
    ∀ a, Nonempty (Presentation r s a c m)

theorem resolve [IsNoetherian Z] [IsReduced Z] [IsClosedImmersion s]
    [IsReduced Y] [IsNoetherian Y] [IsProper c] [Surjective c] [LocallyOfFiniteType q]
    {g : ℕ} (hZ : PrestableFieldFibre (c ≫ q) g) (hY : AtWorstNodal q)
    {m : k ⟶ Z} [IsClosedImmersion m] (hm : m ≫ c = s) (hs : s ≫ q = 𝟙 _)
    (hx : SmoothAt (c ≫ q) (m o)) (he : ¬ SmoothAt q (s o)) (hc : Away c s)
    (h : PointOrLine c m) : Resolved q s c m := by
  rw [PointOrLine, hm] at h
  rcases h with H | ⟨j, H⟩
  · exact (point_impossible hY hZ.nodal hs he hc m hx H).elim
  have : IsClosedImmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  have ht := line_component j hZ.dimension (nontrivial_line j)
  let A := Set.range j
  let i := otherComponentsι A
  have : IsReduced (otherComponentsSubscheme A) :=
    vanishingIdeal_subscheme_isReduced (otherComponentsClosed A)
  have : IsNoetherian (otherComponentsSubscheme A) := by
    have := LocallyOfFiniteType.isLocallyNoetherian i
    have := QuasiCompact.compactSpace_of_compactSpace i
    exact ⟨⟩
  have hR := retained_rest hZ hc i A ht (fibre_range H) (range_otherComponentsι A)
  have hN : AtWorstNodal ((i ≫ c) ≫ q) := by
    rw [Category.assoc]
    exact Clutch.Detach.nodal _ i hZ.nodal A ht (range_otherComponentsι A)
      (cover_rest _ (range_otherComponentsι A))
  exact ⟨_, _, inferInstance, inferInstance, hR, hR.two hY hN hs he,
    fun a => realize hZ hm hs hx j H a⟩

theorem Resolved.against [IsReduced X] [IsNoetherian X] [IsClosedImmersion s]
    {m : k ⟶ Z} (h : Resolved q s c m) (hr : Retained q s r)
    (a : Bool ≃ Branches r s) : Nonempty (Presentation r s a c m) := by
  obtain ⟨W, t, _, _, hW, _, hT⟩ := h
  obtain ⟨e, he⟩ := hr.iso hW
  have he' : e.inv ≫ r = t := by rw [← he, Iso.inv_hom_id_assoc]
  let b : Branches r s ≃ Branches t s := {
    toFun := fun u => ⟨u.val ≫ e.hom, by rw [Category.assoc, he, u.property]⟩
    invFun := fun u => ⟨u.val ≫ e.inv, by rw [Category.assoc, he', u.property]⟩
    left_inv := fun u => Subtype.ext (by
      change (u.val ≫ e.hom) ≫ e.inv = u.val
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
    right_inv := fun u => Subtype.ext (by
      change (u.val ≫ e.inv) ≫ e.hom = u.val
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]) }
  obtain ⟨I⟩ := hT (a.trans b)
  exact I.transfer e he (fun _ => rfl)

theorem Resolved.unique [IsClosedImmersion s] [IsSeparated c]
    {m : k ⟶ Z} {m' : k ⟶ E} {c' : E ⟶ Y}
    (h : Resolved q s c m) (h' : Resolved q s c' m') (hc : Away c s) :
    ∃! f : Z ≅ E, f.hom ≫ c' = c ∧ m ≫ f.hom = m' := by
  obtain ⟨W, t, _, _, hW, ⟨a⟩, hT⟩ := h
  obtain ⟨I⟩ := hT a
  obtain ⟨J⟩ := h'.against hW a
  obtain ⟨e, he, hm⟩ := I.iso J
  refine ⟨e, ⟨he, hm⟩, ?_⟩
  rintro f ⟨hf, hm'⟩
  have ht : (f ≪≫ e.symm).hom ≫ c = c := by
    change (f.hom ≫ e.inv) ≫ c = c
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, hf, he]
  have hu : m ≫ (f ≪≫ e.symm).hom = m := by
    change m ≫ f.hom ≫ e.inv = m
    rw [← Category.assoc, hm', ← hm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ha : f.hom ≫ e.inv = 𝟙 _ := I.aut hW.general hc _ ht hu
  exact Iso.ext ((cancel_mono e.inv).mp (ha.trans e.hom_inv_id.symm))

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
