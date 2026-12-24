import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Universal closedness is detected on a finite jointly surjective
family, by the actual points and closed images on every base change. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A finite jointly surjective family of universally closed composite
maps makes the original morphism universally closed. -/
theorem actualUniversallyClosed_of_finiteJointlySurjective {X S : Scheme.{0}} (g : X ⟶ S)
    {I : Type} [Finite I] {A : I → Scheme.{0}} (f : ∀ i, A i ⟶ X)
    (hCover : ∀ x : X, ∃ (i : I) (y : A i), f i y = x)
    (hClosed : ∀ i, UniversallyClosed (f i ≫ g)) : UniversallyClosed g := by
  constructor
  intro X' S' u v g' H W hW
  let a (i : I) := pullback.fst u (f i)
  let V (i : I) : Set S' := (a i ≫ g') '' ((a i) ⁻¹' W)
  have hV (i : I) : IsClosed (V i) := by
    have _ : UniversallyClosed (f i ≫ g) := hClosed i
    exact (UniversallyClosed.universally_isClosedMap _ _ _
      ((IsPullback.of_hasPullback u (f i)).paste_horiz H)) _
      (hW.preimage (a i).continuous)
  have hEq : g' '' W = ⋃ i, V i := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i, z, hz⟩ := hCover (u y)
      obtain ⟨w, hw, _⟩ :=
        Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback u (f i)) y z hz.symm
      refine Set.mem_iUnion.mpr ⟨i, w, ?_, ?_⟩
      · change a i w ∈ W
        exact hw ▸ hy
      · rw [Scheme.Hom.comp_apply]
        exact congrArg g' hw
    · intro hx
      obtain ⟨i,w,hw,hEq'⟩ := Set.mem_iUnion.mp hx
      exact ⟨a i w, hw, (Scheme.Hom.comp_apply _ _ _).symm.trans hEq'⟩
  rw [hEq]
  exact isClosed_iUnion_of_finite hV

end WP.AlgebraicGeometry.MarkedCurves
