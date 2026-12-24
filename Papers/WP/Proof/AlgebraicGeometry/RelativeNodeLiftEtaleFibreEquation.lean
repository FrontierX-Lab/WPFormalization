import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeLiftOriginalFibreEquation
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! The exact original fibre comparison to the split node yields its local ambient equation. -/

noncomputable section
set_option autoImplicit false

open Algebra IsLocalRing

namespace WP.AlgebraicGeometry

/-- The two true étale algebras of a split fibre identify its defining ideal, so the original
flat local family is cut out by an exact lift of the split product. -/
theorem relativeNodeLiftOriginalFibreEquation_of_etaleFactor_of_finiteKernel
    {R A B K : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing K] [Algebra R A]
      [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] [Module.Flat R B]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (hFG : (RingHom.ker φ.toRingHom).FG)
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ maximalIdeal A) (u v : A) :
    let I := m.map (algebraMap R A)
    let J := I.map φ.toRingHom
    let a := Ideal.Quotient.mk I (u * v)
    let Q := (A ⧸ I) ⧸ Ideal.span {a}
    ∀ [Algebra K Q] [Algebra K (B ⧸ J)] [FormallyEtale K Q] [FormallyEtale K (B ⧸ J)]
      (f : Q →ₐ[K] (B ⧸ J)),
      f.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {a})) =
        Ideal.quotientMap J φ.toRingHom Ideal.le_comap_map →
      ∃ g ∈ RingHom.ker φ.toRingHom, RingHom.ker φ.toRingHom = Ideal.span {g} ∧
        g - u * v ∈ m.map (algebraMap R A) := by
  intro I J a Q _ _ _ _ f hFac
  let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hm)
  let : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
  have hJ : J ≤ maximalIdeal B := by
    rw [← map_maximalIdeal_of_surjective φ.toRingHom surj]
    exact Ideal.map_mono hm
  let : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hJ)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := surj y
    refine ⟨Ideal.Quotient.mk (Ideal.span {a}) (Ideal.Quotient.mk I x), ?_⟩
    change (f.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {a}))) (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk J (φ x)
    rw [hFac, Ideal.quotientMap_mk]
    rfl
  let π := Ideal.Quotient.mk (Ideal.span {a})
  have hK : (RingHom.ker f.toRingHom).comap π =
      (RingHom.ker φ.toRingHom).map (Ideal.Quotient.mk I) := by
    rw [RingHom.comap_ker, hFac, relativeNodeDefiningIdeal_quotientKernel φ surj I]
  have hFGf : (RingHom.ker f.toRingHom).FG := by
    rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective
      (RingHom.ker f.toRingHom), hK]
    exact (hFG.map _).map _
  have hFibre := relativeNodeFibreEtaleImmersion_kernel_of_finiteKernel a f hf hFGf
  rw [hFac, relativeNodeDefiningIdeal_quotientKernel φ surj I] at hFibre
  exact relativeNodeLiftOriginalFibreEquation_of_span_of_finiteKernel φ surj hFG m hm u v hFibre

/-- The same conclusion for the original Noetherian ambient. -/
theorem relativeNodeLiftOriginalFibreEquation_of_etaleFactor
    {R A B K : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing K] [Algebra R A]
      [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [Module.Flat R B]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ maximalIdeal A) (u v : A) :
    let I := m.map (algebraMap R A)
    let J := I.map φ.toRingHom
    let a := Ideal.Quotient.mk I (u * v)
    let Q := (A ⧸ I) ⧸ Ideal.span {a}
    ∀ [Algebra K Q] [Algebra K (B ⧸ J)] [FormallyEtale K Q] [FormallyEtale K (B ⧸ J)]
      (f : Q →ₐ[K] (B ⧸ J)),
      f.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {a})) =
        Ideal.quotientMap J φ.toRingHom Ideal.le_comap_map →
      ∃ g ∈ RingHom.ker φ.toRingHom, RingHom.ker φ.toRingHom = Ideal.span {g} ∧
        g - u * v ∈ m.map (algebraMap R A) :=
  relativeNodeLiftOriginalFibreEquation_of_etaleFactor_of_finiteKernel (K := K) φ surj
    (IsNoetherian.noetherian _) m hm u v

end WP.AlgebraicGeometry
