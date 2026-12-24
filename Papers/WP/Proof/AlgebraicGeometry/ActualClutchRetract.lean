import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedCriterion

/-! Flatness, geometric connectedness and reducedness of a scheme retract over its base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

variable {S X Z : Scheme.{0}} {i : X ⟶ Z} {f : Z ⟶ X}

private theorem flat_split {A B R : Type} [CommRing R] [CommRing A] [CommRing B]
    (t : R →+* A) (u : A →+* B) (v : B →+* A)
    (h : v.comp u = RingHom.id A) (hf : (u.comp t).Flat) : t.Flat := by
  let _ := t.toAlgebra
  let _ := (u.comp t).toAlgebra
  let a : A →ₐ[R] B := ⟨u, fun _ => rfl⟩
  let b : B →ₐ[R] A := ⟨v, fun r => DFunLike.congr_fun h (t r)⟩
  let _ : Module.Flat R B := hf
  exact Module.Flat.of_retract a.toLinearMap b.toLinearMap
    (LinearMap.ext fun x => DFunLike.congr_fun h x)

theorem stalk_split (h : i ≫ f = 𝟙 _) (x : X) :
    ∃ a : Z.presheaf.stalk (i x) ⟶ X.presheaf.stalk (f (i x)),
      f.stalkMap (i x) ≫ a = 𝟙 _ := by
  let _ : IsIso (i ≫ f) := by rw [h]; infer_instance
  refine ⟨i.stalkMap x ≫ inv ((i ≫ f).stalkMap x), ?_⟩
  rw [← Category.assoc, ← Scheme.Hom.stalkMap_comp,IsIso.hom_inv_id]

theorem flat (p : X ⟶ S) (h : i ≫ f = 𝟙 _) [Flat (f ≫ p)] : Flat p := by
  apply Flat.of_stalkMap
  intro x
  have he : f (i x) = x := by rw [← Scheme.Hom.comp_apply,h]; rfl
  obtain ⟨a,ha⟩ := stalk_split h x
  rw [← he]
  apply flat_split _ (f.stalkMap (i x)).hom a.hom (congrArg CommRingCat.Hom.hom ha)
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
  exact Flat.stalkMap _ _

theorem reduced (h : i ≫ f = 𝟙 _) [IsReduced Z] : IsReduced X := by
  apply +allowSynthFailures @AlgebraicGeometry.isReduced_of_isReduced_stalk X
  intro x
  have he : f (i x) = x := by rw [← Scheme.Hom.comp_apply,h]; rfl
  obtain ⟨a,ha⟩ := stalk_split h x
  rw [← he]
  apply isReduced_of_injective (f.stalkMap (i x)).hom
  exact Function.LeftInverse.injective (g := a.hom) (fun z => ConcreteCategory.congr_hom ha z)

theorem connected (h : i ≫ f = 𝟙 _) [ConnectedSpace ↥Z] : ConnectedSpace ↥X := by
  have hs : Function.Surjective f := fun x => ⟨i x, by rw [← Scheme.Hom.comp_apply,h]; rfl⟩
  exact hs.connectedSpace f.continuous

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
