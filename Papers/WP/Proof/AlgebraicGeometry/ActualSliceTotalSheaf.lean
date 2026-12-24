import Papers.WP.Proof.AlgebraicGeometry.ActualSliceOverYonedaPresheaf
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-! The underlying presheaf of an original slice sheaf is a sheaf over its representable base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite

universe u v

namespace WP.AlgebraicGeometry

variable {C : Type v} [Category.{u} C] (J : GrothendieckTopology C) [J.Subcanonical]
  (S : C) (F : Sheaf (J.over S) (Type u))

/-- Compatible total sections glue by first gluing the original base maps and then gluing the
actual fibre sections over that map. -/
theorem actualSliceOverYonedaTotal_isSheaf :
    Presheaf.IsSheaf J ((actualSliceOverYonedaEquiv S).inverse.obj F.obj).left := by
  let D := (actualSliceOverYonedaEquiv S).inverse.obj F.obj
  change Presheaf.IsSheaf J D.left
  rw [isSheaf_iff_isSheaf_of_type]
  intro X R hR a ha
  let b := a.map D.hom
  have hb : b.Compatible := Presieve.FamilyOfElements.Compatible.map D.hom ha
  have hY : Presieve.IsSheafFor (yoneda.obj S) (R : Presieve X) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J) (yoneda.obj S)) R hR
  let p : X ⟶ S := hY.amalgamate b hb
  have hp : b.IsAmalgamation p := hY.isAmalgamation hb
  let P : Over S := Over.mk p
  let R' : Sieve P := (Sieve.overEquiv P).symm R
  have hR' : R' ∈ (J.over S) P := J.overEquiv_symm_mem_over P R hR
  let a' : Presieve.FamilyOfElements F.obj (R' : Presieve P) := fun Y f hf =>
    let h := (Sieve.overEquiv_symm_iff R f).1 hf
    (actualSliceOverYonedaPoints S F.obj Y).symm
      ⟨a f.left h, (hp f.left h).symm.trans (Over.w f)⟩
  have ha' : a'.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h
    apply (actualSliceOverYonedaPoints S F.obj Z).injective
    apply Subtype.ext
    simp only [actualSliceOverYonedaPoints_map, a', Equiv.apply_symm_apply]
    exact ha g₁.left g₂.left ((Sieve.overEquiv_symm_iff R f₁).1 hf₁)
      ((Sieve.overEquiv_symm_iff R f₂).1 hf₂) (congrArg (fun f => f.left) h)
  have hF : Presieve.IsSheafFor F.obj (R' : Presieve P) :=
    ((isSheaf_iff_isSheaf_of_type _ _).1 F.property) R' hR'
  let x' := hF.amalgamate a' ha'
  let x := (actualSliceOverYonedaPoints S F.obj P x').val
  refine ⟨x, ?_, ?_⟩
  · intro Y f hf
    let g : Over.mk (f ≫ p) ⟶ P := Over.homMk f
    have hg : R' g := (Sieve.overEquiv_symm_iff R g).2 hf
    have hv := congrArg (fun t => (actualSliceOverYonedaPoints S F.obj _ t).val)
      (hF.valid_glue ha' g hg)
    simpa only [actualSliceOverYonedaPoints_map, a', Equiv.apply_symm_apply] using! hv
  · intro y hy
    have hybase : D.hom.app (op X) y = p := (hY b hb).unique (hy.map D.hom) hp
    let y' := (actualSliceOverYonedaPoints S F.obj P).symm ⟨y, hybase⟩
    have hy' : a'.IsAmalgamation y' := by
      intro Y f hf
      apply (actualSliceOverYonedaPoints S F.obj Y).injective
      apply Subtype.ext
      simp only [actualSliceOverYonedaPoints_map, y', a', Equiv.apply_symm_apply]
      exact hy f.left ((Sieve.overEquiv_symm_iff R f).1 hf)
    have he : y' = x' := (hF a' ha').unique hy' (hF.isAmalgamation ha')
    have h := congrArg (fun t => (actualSliceOverYonedaPoints S F.obj P t).val) he
    simpa only [y', x, Equiv.apply_symm_apply] using h

end WP.AlgebraicGeometry
