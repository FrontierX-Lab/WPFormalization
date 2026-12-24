import Papers.WP.Proof.AlgebraicGeometry.ActualClopenSectionRingProduct
import Mathlib.AlgebraicGeometry.Limits

/-! A finite union of the retained normalized affine opens is affine, including
when two original attachments lie on the same retained component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type} [Finite ι] {Y : ι → Scheme.{0}}
    (p : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (p i)]
    (hCover : (⨆ i, (p i).opensRange) = ⊤)
    (hPair : Pairwise (fun i j => Disjoint (p i).opensRange (p j).opensRange))
    (k : ι) (hk : IsClosed (Set.range (p k))) (U : X.Opens)

private abbrev Retained := {i : ι // i ≠ k}
private abbrev O (i : Retained k) := (p i.val).opensRange ⊓ U

include hCover hPair in
omit [Finite ι] in
/-- The actual complement inside the given open is the disjoint union of its retained pieces. -/
theorem actualClopenComplement_inf_eq_retainedSup :
    actualClopenComplement (p k) hk ⊓ U = ⨆ i : Retained k, O p k U i := by
  ext x
  constructor
  · rintro ⟨hx, hxU⟩
    have hTop : x ∈ ⨆ i, (p i).opensRange := hCover.symm ▸ Opens.mem_top x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hTop
    have hNe : i ≠ k := fun he => hx (he ▸ hi)
    exact Opens.mem_iSup.mpr ⟨⟨i, hNe⟩, hi, hxU⟩
  · intro hx
    obtain ⟨i, hi, hxU⟩ := Opens.mem_iSup.mp hx
    refine ⟨?_, hxU⟩
    intro hBad
    exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr (hPair i.property)) hi hBad

include hCover hPair in
/-- The actual retained normalization is affine on the genuine exceptional chart. -/
theorem actualClopenRetained_isAffine (hAff : ∀ i, i ≠ k → IsAffineOpen ((p i) ⁻¹ᵁ U)) :
    IsAffineOpen (actualClopenComplement (p k) hk ⊓ U) := by
  rw [actualClopenComplement_inf_eq_retainedSup p hCover hPair k hk U]
  apply IsAffineOpen.iSup_of_disjoint
  · intro i
    rw [show O p k U i = (p i.val) ''ᵁ ((p i.val) ⁻¹ᵁ U) from
      ((p i.val).image_preimage_eq_opensRange_inf U).symm]
    exact (hAff i.val i.property).image_of_isOpenImmersion _
  · intro i j hij
    exact (hPair (fun he => hij (Subtype.ext he))).mono inf_le_left inf_le_left

end WP.AlgebraicGeometry.MarkedCurves
