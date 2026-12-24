import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! The exact inverse image of a genuine affine open under an affine
étale source over a separated scheme supplies literal faithfully flat
coefficients when the open is contained in its actual image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [X.IsSeparated] [IsAffine Y] (f : Y ⟶ X)
  (V : X.affineOpens)

private theorem sourceIsAffineHom : IsAffineHom f := by
  let e := specZIsTerminal.from X
  let _ : IsAffineHom (f ≫ e) := inferInstance
  exact IsAffineHom.of_comp f e

/-- The literal inverse image of the actual affine open is affine. -/
theorem actualAffineSource_pullbackAffineImageOpen_isAffine :
    IsAffine (pullback f V.val.ι) := by
  let _ : IsAffineHom f := sourceIsAffineHom f
  let _ : IsAffine V.val.toScheme := V.property
  exact isAffine_of_isAffineHom (pullback.snd f V.val.ι)

/-- When the actual affine open is inside the image of the étale
source, the literal global coefficient map of its inverse image is
faithfully flat. -/
theorem actualAffineEtaleSource_pullbackAffineImageOpen_faithfullyFlat
    [Etale f] (h : (V.val : Set X) ⊆ Set.range f) :
    (pullback.snd f V.val.ι).appTop.hom.FaithfullyFlat := by
  let _ : IsAffine V.val.toScheme := V.property
  let _ : IsAffine (pullback f V.val.ι) := actualAffineSource_pullbackAffineImageOpen_isAffine f V
  let p := pullback.snd f V.val.ι
  have hp : Surjective p := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := h x.property
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback f V.val.ι) y x hy
    exact ⟨z, hz⟩
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine p).mp ⟨inferInstance, hp⟩

end WP.AlgebraicGeometry.MarkedCurves
