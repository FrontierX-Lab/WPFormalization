import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameCover
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProjChartBasis

/-! The intersection of the two Proj charts is the basic open of the section ratio. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


variable [GradedAlgebra G]

open PencilLift
variable (hs : s ∈ G 1) (ht : t ∈ G 1)

include hs ht in
theorem ratio_basic :
    (Proj G).basicOpen (Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))) =
      Proj.basicOpen G t ⊓ Proj.basicOpen G s := by
  let U := Proj.basicOpen G t
  let a := Away.mk G ht 1 s (by simpa using hs)
  let x := Proj.awayToSection G t a
  let e := Proj.basicOpenIsoSpec G t ht Nat.one_pos
  have he : Away.isLocalizationElem ht hs = a := by
    simp [Away.isLocalizationElem, a]
  have h1 := Proj.awayι_preimage_basicOpen (𝒜 := G) ht Nat.one_pos hs Nat.one_pos
  rw [he] at h1
  have h : U.ι ⁻¹ᵁ (Proj G).basicOpen x = U.ι ⁻¹ᵁ Proj.basicOpen G s := by
    calc
      _ = U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen x :=
          (Scheme.Opens.toSpecΓ_preimage_basicOpen U x).symm
      _ = e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
        rw [show e.hom = U.toSpecΓ ≫ Spec.map (Proj.awayToSection G t) from rfl,
          Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen]
      _ = _ := by
        rw [← h1, ← Proj.basicOpenIsoSpec_inv_ι, ← Scheme.Hom.comp_preimage]
        change (e.hom ≫ e.inv ≫ U.ι) ⁻¹ᵁ _ = _
        rw [Iso.hom_inv_id_assoc]
  have hh := congrArg (fun W => U.ι ''ᵁ W) h
  rw [U.ι.image_preimage_eq_opensRange_inf, U.ι.image_preimage_eq_opensRange_inf,
    U.opensRange_ι, inf_eq_right.mpr ((Proj G).basicOpen_le x)] at hh
  exact hh

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
