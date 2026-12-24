import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineCartesianRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualProperSheafQuotientFiniteFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativePointGeometricInjectivity

/-! Detect the relative isomorphism locus of a proper map preserving all sections. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

/-- Closedness of the second map suffices to obtain a neighbourhood on the base. -/
theorem actualProperSheafQuotient_isIso_near_geometricPoint {X Y S : Scheme.{0}}
    (c : X ⟶ Y) (q : Y ⟶ S) [IsProper c] (hq : IsClosedMap q)
    (hApp : ∀ U : Y.Opens, IsIso (c.app U)) (s : S)
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (a b : Spec (CommRingCat.of K) ⟶ X),
      q (c (a (IsLocalRing.closedPoint K))) = s → a ≫ c = b ≫ c → a = b) :
    ∃ V : S.Opens, s ∈ V ∧ IsIso (c ∣_ (q ⁻¹ᵁ V)) := by
  let I := {U : Y.Opens // IsIso (c ∣_ U)}
  let B : Y.Opens := ⨆ i : I, i.val
  let V : S.Opens := ⟨(q '' (B : Set Y)ᶜ)ᶜ, (hq _ B.isOpen.isClosed_compl).isOpen_compl⟩
  have hV : s ∈ V := by
    rintro ⟨y, hy, e⟩
    have hf := (actualRelativePointGeometricInjectivity c q s H y e).finite
    obtain ⟨U, hU, hu⟩ := actualProperSheafQuotient_isIso_near_finiteFibre c hApp y hf
    exact hy (Opens.mem_iSup.mpr ⟨⟨U, hu⟩, hU⟩)
  let W := q ⁻¹ᵁ V
  refine ⟨V, hV, IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms Scheme) (f := c ∣_ W) ?_⟩
  intro z
  have hz : W.ι z ∈ B := by
    by_contra hn
    exact z.prop ⟨W.ι z, hn, rfl⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
  refine ⟨W.ι ⁻¹ᵁ i.val, hi, ?_⟩
  apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictRestrict c W (W.ι ⁻¹ᵁ i.val))).mpr
  apply isIso_actualMorphismRestrict_of_le c _ i.property
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

end WP.AlgebraicGeometry
