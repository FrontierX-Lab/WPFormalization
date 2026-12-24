import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! A square of schemes is Cartesian when its restrictions to an open cover are Cartesian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- Cartesian squares descend from the actual restrictions on an open cover of the upper right scheme. -/
theorem isPullback_of_openCover_upperRight {X Y S T : Scheme.{u}}
    {f : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ T} {g : S ⟶ T}
    (w : CommSq f p q g) (𝒰 : Y.OpenCover)
    (h : ∀ i, IsPullback (pullback.snd f (𝒰.f i)) (pullback.fst f (𝒰.f i) ≫ p) (𝒰.f i ≫ q) g) :
    IsPullback f p q g := by
  let f' := pullback.lift f p w.w
  let r := pullback.fst q g
  have : IsIso f' := by
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
      (𝒰.pullback₁ r)).mpr fun i => ?_
    let j := 𝒰.f i
    let sX := (IsPullback.of_hasPullback f j).flip
    let sY := (IsPullback.of_hasPullback r j).flip
    let t := sY.paste_vert (IsPullback.of_hasPullback q g)
    let e := (h i).isoPullback ≪≫ t.isoPullback.symm
    have h₁ : e.hom ≫ pullback.snd r j = pullback.snd f j := by
      dsimp only [e, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, t.isoPullback_inv_fst, (h i).isoPullback_hom_fst]
    have h₂ : e.hom ≫ pullback.fst r j ≫ pullback.snd q g = pullback.fst f j ≫ p := by
      dsimp only [e, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, t.isoPullback_inv_snd, (h i).isoPullback_hom_snd]
    have h₃ : e.hom ≫ pullback.fst r j = pullback.fst f j ≫ f' := by
      apply pullback.hom_ext
      · change (e.hom ≫ pullback.fst r j) ≫ r = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.assoc, pullback.lift_fst]
        exact pullback.condition.symm
      · rw [Category.assoc, Category.assoc, pullback.lift_snd]
        exact h₂
    have hWhole : IsPullback (e.hom ≫ pullback.snd r j) (pullback.fst f j) j (f' ≫ r) := by
      rw [h₁, pullback.lift_fst]
      exact sX
    let hLeft := hWhole.of_right h₃ sY
    change IsIso (pullback.snd f' (pullback.fst r j))
    rw [← hLeft.flip.isoPullback_inv_snd]
    infer_instance
  exact IsPullback.of_iso_pullback w (asIso f') (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end AlgebraicGeometry
