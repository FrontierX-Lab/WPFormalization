import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeFlatPrincipalEquation
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeFibreEtaleImmersion

/-! Lifting the exact split fibre equation as the generator of the actual original ambient
kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra IsLocalRing

namespace WP.AlgebraicGeometry

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The actual kernel of a surjective defining map on quotients is the image of the original
kernel. -/
theorem relativeNodeDefiningIdeal_quotientKernel (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (I : Ideal A) :
    RingHom.ker (Ideal.quotientMap (I.map φ.toRingHom) φ.toRingHom Ideal.le_comap_map) =
      (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk I) := by
  let q := Ideal.Quotient.mk I
  let Q := Ideal.quotientMap (I.map φ.toRingHom) φ.toRingHom Ideal.le_comap_map
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  change (RingHom.ker Q).comap q = _
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, RingHom.comap_ker]
  have hQ : Q.comp q = (Ideal.Quotient.mk (I.map φ.toRingHom)).comp φ.toRingHom :=
    Ideal.quotientMap_comp_mk Ideal.le_comap_map
  rw [hQ, ← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective φ.toRingHom surj,
    ← RingHom.ker_eq_comap_bot, sup_comm]

/-- The original flat family has a principal local ambient equation whose residue is the actual
split product, with no change of its coefficient. -/
theorem relativeNodeLiftOriginalFibreEquation_of_span_of_finiteKernel
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (hFG : (RingHom.ker φ.toRingHom).FG)
    [Module.Flat R B] [IsLocalRing A]
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ maximalIdeal A)
    (u v : A)
    (hFibre : (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk (m.map (algebraMap R A))) =
      Ideal.span {Ideal.Quotient.mk (m.map (algebraMap R A)) (u * v)}) :
    ∃ g ∈ RingHom.ker φ.toRingHom, RingHom.ker φ.toRingHom = Ideal.span {g} ∧
      g - u * v ∈ m.map (algebraMap R A) := by
  let I := m.map (algebraMap R A)
  let q := Ideal.Quotient.mk I
  let J := RingHom.ker φ.toRingHom
  have hq : q (u * v) ∈ J.map q := by
    change q (u * v) ∈ (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk I)
    rw [hFibre]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨g, hg, hEq⟩ := Ideal.mem_image_of_mem_map_of_surjective q Ideal.Quotient.mk_surjective hq
  have hFibre' : J.map q = Ideal.span {q g} := by
    change (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk I) = Ideal.span {q g}
    rw [hEq, hFibre]
  exact ⟨g, hg, relativeNodeDefiningIdeal_span_of_fibre_of_finiteKernel φ surj hFG m hm g hg
    hFibre',
    Ideal.Quotient.eq.mp hEq⟩

/-- The same conclusion for the original Noetherian ambient. -/
theorem relativeNodeLiftOriginalFibreEquation_of_span
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    [Module.Flat R B] [IsLocalRing A] [IsNoetherianRing A]
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ maximalIdeal A)
    (u v : A)
    (hFibre : (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk (m.map (algebraMap R A))) =
      Ideal.span {Ideal.Quotient.mk (m.map (algebraMap R A)) (u * v)}) :
    ∃ g ∈ RingHom.ker φ.toRingHom, RingHom.ker φ.toRingHom = Ideal.span {g} ∧
      g - u * v ∈ m.map (algebraMap R A) :=
  relativeNodeLiftOriginalFibreEquation_of_span_of_finiteKernel φ surj
    (IsNoetherian.noetherian _) m hm u v hFibre

end WP.AlgebraicGeometry
