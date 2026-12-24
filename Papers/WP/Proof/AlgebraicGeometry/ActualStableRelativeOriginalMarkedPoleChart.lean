import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierIdeal
import Mathlib.AlgebraicGeometry.Stalk

/-! The literal marking on a local base gives its original affine pole chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin n)

set_option maxHeartbeats 1100000 in
-- The chosen chart is the original effective Cartier chart over the closed base point.
/-- The original affine Cartier chart contains the whole marked section over the local ring.
Its intersection with the genuine punctured complement is exactly the parameter's basic open. -/
theorem exists_actualStableRelativeOriginalMarkedPoleChart :
    let X := F.prestable.curve
    let p := F.prestable.marks i
    ∃ (U : X.affineOpens) (V : X.Opens) (t : Γ(X, U.val)) (ε : Γ(X, U.val) →+* R),
      (V : Set X) = (Set.range p)ᶜ ∧ U.val ⊔ V = ⊤ ∧ X.basicOpen t = U.val ⊓ V ∧
      t ∈ nonZeroDivisorsRight Γ(X, U.val) ∧ p.ker.ideal U = Ideal.span {t} ∧
      ∃ h : p ⁻¹ᵁ U.val = ⊤,
        ε = (p.appLE U.val ⊤ h.ge ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom ∧
        RingHom.ker ε = Ideal.span {t} := by
  let X := F.prestable.curve
  let S := Spec (CommRingCat.of R)
  let p := F.prestable.marks i
  let : IsClosedImmersion p := stableMarked_section_isClosedImmersion F i
  obtain ⟨U, t, hClosed, hIdeal, hRegular⟩ :=
    actualStableMarkedIdeal_effectiveCartier_over_any_base F i (p (IsLocalRing.closedPoint R))
  have hPre : p ⁻¹ᵁ U.val = ⊤ :=
    IsLocalRing.closed_point_mem_iff.mp
      (show IsLocalRing.closedPoint R ∈ p ⁻¹ᵁ U.val from hClosed)
  let V : X.Opens := ⟨(Set.range p)ᶜ, p.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let ev := (p.appLE U.val ⊤ hPre.ge ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom
  have hCover : U.val ⊔ V = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ Set.range p
    · obtain ⟨z, rfl⟩ := hx
      exact Or.inl (show z ∈ p ⁻¹ᵁ U.val from hPre.symm ▸ Opens.mem_top z)
    · exact Or.inr hx
  have hs := p.ker.coe_support_inter U
  rw [hIdeal, X.zeroLocus_span, X.zeroLocus_singleton, Scheme.Hom.support_ker,
    p.isClosedEmbedding.isClosed_range.closure_eq] at hs
  have hBasic : X.basicOpen t = U.val ⊓ V := by
    apply Opens.ext
    ext x
    constructor
    · intro hx
      have hxU := X.basicOpen_le t hx
      refine ⟨hxU, ?_⟩
      intro h
      exact ((hs ▸ (show x ∈ Set.range p ∩ U.val from ⟨h, hxU⟩)).1) hx
    · rintro ⟨hxU, hxV⟩
      by_contra hx
      exact hxV ((hs.symm ▸ (show x ∈ (↑(X.basicOpen t) : Set X)ᶜ ∩ U.val from ⟨hx, hxU⟩)).1)
  refine ⟨U, V, t, ev, rfl, hCover, hBasic, hRegular, hIdeal, hPre, rfl, ?_⟩
  let E := (eqToIso hPre).op
  have he : (homOfLE hPre.ge).op = E.inv := Subsingleton.elim _ _
  have hApp : p.appLE U.val ⊤ hPre.ge = p.app U.val ≫ (S.presheaf.mapIso E).inv := by
    simp only [Scheme.Hom.appLE, he, Functor.mapIso_inv]
    rfl
  have hInj : Function.Injective
      ((S.presheaf.mapIso E).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  change RingHom.ker (p.appLE U.val ⊤ hPre.ge ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom = _
  rw [hApp, Category.assoc, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ hInj, ← Scheme.Hom.ker_apply, hIdeal]

end WP.AlgebraicGeometry.MarkedCurves
