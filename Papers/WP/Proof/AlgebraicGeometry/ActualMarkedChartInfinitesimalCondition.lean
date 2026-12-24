import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleInfinitesimalTest
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartArbitraryBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalUniversalExtraMark

/-! Étale comparisons over all tests from their values on irreducible families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W)

/-- A comparison with an irreducible family forces irreducibility at every geometric
point in the source. -/
theorem irreducible_field (hF : ActualMarkedIrreducibleFibres F)
    {K : Type} [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ W) :
    IrreducibleSpace ↥(pullback G.prestable.projection (y ≫ C.left)) := by
  let D := C.reindex y
  let e := D.rightCart.isoPullback.symm ≪≫ D.leftCart.isoPullback
  let : IrreducibleSpace ↥(pullback F.prestable.projection D.right) := hF K D.right
  exact Function.Surjective.irreducibleSpace e.hom.continuous e.hom.homeomorph.surjective

private theorem field_factors {K A : Type} [Field K] [CommRing A]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    ∃ z : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (A ⧸ I)),
      z ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = y := by
  let u := Spec.preimage y
  have h : ∀ a ∈ I, u.hom a = 0 := by
    intro a ha
    have ha' := Ideal.pow_mem_pow ha 2
    rw [hI, Ideal.mem_bot] at ha'
    exact sq_eq_zero_iff.mp (by rw [← map_pow, ha', map_zero])
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I u.hom h)), ?_⟩
  rw [← Spec.map_comp]
  apply Eq.trans _ (Spec.map_preimage y)
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk I u.hom h)

/-- If the comparison has a section on a square-zero thickening's closed part,
every geometric fibre on the entire test is irreducible. -/
theorem irreducible_of_quotient (hF : ActualMarkedIrreducibleFibres F)
    {A : Type} [CommRing A] (I : Ideal A) (hI : I ^ 2 = ⊥)
    (s : Spec (CommRingCat.of A) ⟶ T) (x : Spec (CommRingCat.of (A ⧸ I)) ⟶ W)
    (hx : x ≫ C.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s) :
    ActualMarkedIrreducibleFibres (cartesianStableFamily G s) := by
  intro K hK hAlg y
  obtain ⟨z, hz⟩ := field_factors I hI y
  let e := iteratedPullbackIso G.prestable.projection s y
  have h := C.irreducible_field hF (z ≫ x)
  rw [Category.assoc, hx, ← Category.assoc, hz] at h
  exact Function.Surjective.irreducibleSpace e.inv.continuous e.inv.homeomorph.surjective

/-- Étale descent from irreducible test families to arbitrary test families for a
representable chart with geometrically irreducible fibres. -/
theorem etale_of_irreducible_tests [LocallyOfFinitePresentation C.left]
    (hc : C.Universal) (hF : ActualMarkedIrreducibleFibres F)
    (h : ∀ {X : Scheme.{0}} (s : X ⟶ T),
      ActualMarkedIrreducibleFibres (cartesianStableFamily G s) →
      ∃ (U : Scheme.{0}) (D : MarkedChartSpan (s ≫ q) p
        (cartesianStableFamily G s) F U), D.Universal ∧ Etale D.left) :
    Etale C.left := by
  apply EtaleTest.etale
  intro A _ I hI s x hx U u v hu
  obtain ⟨Y, D, hd, he⟩ := h s (C.irreducible_of_quotient hF I hI s x hx)
  obtain ⟨k, hk⟩ := C.universal_pullback_left s D hc hd
  have hp : Etale (pullback.snd C.left s) := by
    rw [← hk.isoPullback_inv_snd]
    infer_instance
  rw [← hu.isoPullback_hom_snd]
  infer_instance

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves
