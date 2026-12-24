import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedPrestable

/-! A marked automorphism of the detached curve extends by the identity on the tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach


open SepTree.Cutting

variable {S X Y Z : Scheme.{0}} {n : ℕ}
    {p : X ⟶ S} {r : Z ⟶ S} {a : S ⟶ Y}
    {i : X ⟶ Z} {j : Y ⟶ Z} [Mono i]
    {u : Fin (n + 1) → (S ⟶ X)} {v : Fin n → (S ⟶ Z)}

theorem finite (hi : i ≫ r = p) (h : IsPushout (u (Fin.last n)) a i j)
    (hv : ∀ t : Fin n, u t.castSucc ≫ i = v t) (hf : Finite (MarkedFamilyIso r r v v)) :
    Finite (MarkedFamilyIso p p u u) := by
  let T := MarkedFamilyIso p p u u
  let e (f : T) : Z ⟶ Z := h.desc (f.iso.hom ≫ i) j
    (by rw [← Category.assoc,f.marks,h.w])
  have he (f : T) : i ≫ e f = f.iso.hom ≫ i := h.inl_desc _ _ _
  have hj (f : T) : j ≫ e f = j := h.inr_desc _ _ _
  have inv (f g : T) (hu : f.iso.hom ≫ g.iso.hom = 𝟙 _) : e f ≫ e g = 𝟙 _ := by
    apply h.hom_ext
    · rw [← Category.assoc,he,Category.assoc,he,← Category.assoc,hu,
        Category.id_comp,Category.comp_id]
    rw [← Category.assoc,hj,hj,Category.comp_id]
  let E (f : T) : Z ≅ Z :=
    ⟨e f,e f.symm,inv f f.symm f.iso.hom_inv_id,inv f.symm f f.iso.inv_hom_id⟩
  have he' (f : T) : e f ≫ r = r := by
    apply h.hom_ext
    · rw [← Category.assoc,he,Category.assoc,hi,f.hom_over]
    rw [← Category.assoc,hj]
  have hv' (f : T) (t : Fin n) : v t ≫ e f = v t := by
    rw [← hv,Category.assoc,he,← Category.assoc,f.marks]
  let F : T → MarkedFamilyIso r r v v := fun f => ⟨E f,he' f,hv' f⟩
  apply Finite.of_injective F
  intro f g hfg
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (cancel_mono i).mp
  rw [← he,← he]
  exact congrArg (fun l : MarkedFamilyIso r r v v => i ≫ l.iso.hom) hfg

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
