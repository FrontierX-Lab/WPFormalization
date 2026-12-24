import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenEvaluationScalarChange
import Papers.WP.Proof.AlgebraicGeometry.IdealDualMarkingLineLocalDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres

/-! Over a local base the quotient line of a nodal section is trivial on
the entire given affine chart containing the section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R]

private theorem descend_line [IsLocalRing R] {A D : Type} [CommRing A] [CommRing D]
    [IsNoetherianRing A] [Algebra A D] [Module.Flat A D]
    (I : Ideal A) (J : Ideal D) (he : I.map (algebraMap A D) = J)
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤) (ρ : R →+* A) (ρ' : R →+* D)
    (hρ : Function.Surjective ((Ideal.Quotient.mk I).comp ρ))
    (hρ' : Function.Surjective ((Ideal.Quotient.mk J).comp ρ'))
    (h : ∀ r, algebraMap A D (ρ r) = ρ' r)
    (e : IdealDualCoefficientCokernel J ≃ₗ[D ⧸ J] D ⧸ J) :
    Nonempty (IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I) := by
  subst J
  let J := I.map (algebraMap A D)
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let _ : Nontrivial (D ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let _ : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' _ hρ
  let _ : IsLocalRing (D ⧸ J) := IsLocalRing.of_surjective' _ hρ'
  let _ : IsLocalHom (idealDualClosedMarkBaseMap (S := D) I) := by
    apply IsLocalHom.of_surjective
    intro z
    obtain ⟨r,rfl⟩ := hρ' z
    refine ⟨Ideal.Quotient.mk I (ρ r),?_⟩
    rw [idealDualClosedMarkBaseMap, Ideal.Quotient.algebraMap_quotient_map_quotient, h]
    rfl
  exact ⟨idealDualMarkingLine_localDescend (S := D) I e⟩

variable {Y : Scheme.{0}} (q : Y ⟶ Spec (CommRingCat.of R))
    (σ : Spec (CommRingCat.of R) ⟶ Y) [IsClosedImmersion σ]
    (B : Y.affineOpens)

private abbrev I := σ.ker.ideal B

/-- The ideal on the original affine chart is the kernel of the actual
evaluation in the ground ring. -/
theorem actualMarkedOpenEvaluation_kernel (hB : σ ⁻¹ᵁ B.val = ⊤) :
    I σ B = RingHom.ker (actualMarkedOpenEvaluation σ B.val hB.ge) := by
  let t := actualMarkedOpenEvaluation σ B.val hB.ge
  change I σ B = RingHom.ker t
  rw [I, σ.ker_apply]
  unfold t actualMarkedOpenEvaluation
  have hi : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
  rw [CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hi]
  unfold Scheme.Hom.appLE
  rw [CommRingCat.hom_comp]
  let e := (eqToIso hB).op
  have he' : (homOfLE hB.ge).op = e.inv := Subsingleton.elim _ _
  rw [he']
  apply (RingHom.ker_comp_of_injective _ _).symm
  exact (ConcreteCategory.bijective_of_isIso
    ((Spec (CommRingCat.of R)).presheaf.mapIso e).inv).1

private theorem ground_surjective (hσ : σ ≫ q = 𝟙 _) (hB : σ ⁻¹ᵁ B.val = ⊤) :
    Function.Surjective ((Ideal.Quotient.mk (I σ B)).comp (affineGroundConstants q B.val).hom) := by
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨actualMarkedOpenEvaluation σ B.val hB.ge r,?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, actualMarkedOpenEvaluation_kernel σ B hB,
    RingHom.mem_ker, map_sub]
  exact sub_eq_zero.mpr (actualMarkedOpenEvaluation_ground q σ hσ B.val hB.ge _)

variable [IsLocalRing R] [IsNoetherianRing R] [IsLocallyNoetherian Y]
    [Flat q] [LocallyOfFiniteType q]

set_option maxHeartbeats 2400000 in
-- Descend a trivialization from a smaller affine along a flat chart with local quotient rings.
/-- On every affine open containing the whole mark, the original quotient
is a free line over the full marking ring. -/
theorem actualNodalSection_wholeAffineLine (hσ : σ ≫ q = 𝟙 _) (hB : σ ⁻¹ᵁ B.val = ⊤)
    (hNodal : HasActualNodalFieldFibres q) :
    Nonempty (IdealDualCoefficientCokernel (I σ B) ≃ₗ[Γ(Y, B.val) ⧸ I σ B]
      Γ(Y, B.val) ⧸ I σ B) := by
  let x := IsLocalRing.closedPoint R
  obtain ⟨U,hU,⟨e⟩⟩ := actualNodalSection_lineNeighbourhood_exists q σ hσ hNodal x
  have hx : σ x ∈ B.val := show x ∈ σ ⁻¹ᵁ B.val by rw [hB]; exact trivial
  obtain ⟨V,hV,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show σ x ∈ U.val ⊓ B.val from ⟨hU,hx⟩)
  let C : Y.affineOpens := ⟨V,hV⟩
  have hC : σ ⁻¹ᵁ C.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem σ hxV
  let k : C.val ≤ B.val := fun _ hz => (hVU hz).2
  let l : C.val ≤ U.val := fun _ hz => (hVU hz).1
  let φ := Y.presheaf.map (homOfLE k).op
  let _ := φ.hom.toAlgebra
  let _ : IsOpenImmersion (Spec.map φ) :=
    affineOpenCoefficientRestriction_isOpenImmersion B.property C.property k
  let _ : Module.Flat Γ(Y, B.val) Γ(Y, C.val) :=
    (HasRingHomProperty.Spec_iff (P := @Flat) (φ := φ)).mp (inferInstance : Flat (Spec.map φ))
  let _ : IsNoetherianRing Γ(Y, B.val) := IsLocallyNoetherian.component_noetherian B
  have hI : I σ B ≠ ⊤ := by
    rw [actualMarkedOpenEvaluation_kernel σ B hB]; exact RingHom.ker_ne_top _
  have hJ : I σ C ≠ ⊤ := by
    rw [actualMarkedOpenEvaluation_kernel σ C hC]; exact RingHom.ker_ne_top _
  exact descend_line (I σ B) (I σ C) (σ.ker.map_ideal (V := B) (U := C) k)
    hI hJ _ _ (ground_surjective q σ B hσ hB) (ground_surjective q σ C hσ hC)
    (fun r => ConcreteCategory.congr_hom (affineGroundConstants_restrict q k) r)
    (actualClosedMarkLineRestrict σ (U := U) (V := C) l e)

end WP.AlgebraicGeometry.MarkedCurves
