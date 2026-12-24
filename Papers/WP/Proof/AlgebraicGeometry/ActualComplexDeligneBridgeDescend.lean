import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeRigid

/-! A map out of the nodal source descends exactly when it agrees on the two branches. -/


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

theorem junction {j : E ⟶ Z} [Mono j] {i : X ⟶ Z} {b : E ⟶ k}
    (h : j ≫ c = b ≫ s) (hs : s ≫ q = 𝟙 _)
    (a : Bool ≃ Branches (i ≫ c) s) (d : Bool → (k ⟶ E))
    (hd : ∀ t, (a t).val ≫ i = d t ≫ j)
    (v : k ⟶ E) (u : k ⟶ X) (he : v ≫ j = u ≫ i) (hv : v ≫ j ≫ c ≫ q = 𝟙 _) :
    ∃ t, v = d t ∧ u = (a t).val := by
  have hb : v ≫ b = 𝟙 _ := by
    rw [← Category.assoc j, h, Category.assoc b, hs, Category.comp_id] at hv
    exact hv
  have hu : u ≫ i ≫ c = s := by
    rw [← Category.assoc, ← he, Category.assoc, h, ← Category.assoc, hb, Category.id_comp]
  obtain ⟨t, ht⟩ := a.surjective ⟨u, hu⟩
  have ht' : (a t).val = u := congrArg Subtype.val ht
  refine ⟨t, (cancel_mono j).mp ?_, ht'.symm⟩
  rw [← hd, ht', he]

theorem descend [IsNoetherian Z] [IsReduced Z] [IsReduced E]
    {g : ℕ} (hZ : PrestableFieldFibre (c ≫ q) g)
    (j : E ⟶ Z) [IsClosedImmersion j] (ht : Set.range j ∈ irreducibleComponents Z)
    {b : E ⟶ k} (h : j ≫ c = b ≫ s) (hs : s ≫ q = 𝟙 _) :
    let i := otherComponentsι (Set.range j)
    ∀ (a : Bool ≃ Branches (i ≫ c) s) (d : Bool → (k ⟶ E)),
      (∀ t, (a t).val ≫ i = d t ≫ j) →
      ∀ {W : Scheme.{0}} (u : otherComponentsSubscheme (Set.range j) ⟶ W) (v : E ⟶ W),
        (∀ t, (a t).val ≫ u = d t ≫ v) →
        ∃! w : Z ⟶ W, i ≫ w = u ∧ j ≫ w = v := by
  intro i a d hd W u v hu
  have H := closedComponent_isPushout_with_otherComponents (Set.range j) j rfl
  have he : pullback.fst j i ≫ v = pullback.snd j i ≫ u := by
    obtain ⟨l, hl, ⟨hL⟩⟩ := actualNodal_closedComponentIntersection_rationalPoints_isColimit
      (c ≫ q) hZ (Set.range j) ht j rfl
    apply Cofan.IsColimit.hom_ext hL
    intro x
    have hp : (l x ≫ pullback.fst j i) ≫ j = (l x ≫ pullback.snd j i) ≫ i := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨t, hf, hs'⟩ := junction h hs a d hd _ _ hp
      ((Category.assoc _ _ _).trans (hl x))
    change l x ≫ pullback.fst j i ≫ v = l x ≫ pullback.snd j i ≫ u
    rw [← Category.assoc, ← Category.assoc, hf, hs', hu]
  refine ⟨H.desc v u he, ⟨H.inr_desc _ _ _, H.inl_desc _ _ _⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact H.hom_ext (hw'.trans (H.inl_desc _ _ _).symm) (hw.trans (H.inr_desc _ _ _).symm)

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
