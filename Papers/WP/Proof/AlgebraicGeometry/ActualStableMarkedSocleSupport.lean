import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleChart
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePrimeSpecializationReduced

/-! The nonzero locus of the infinitesimal displacement on the original closed
fibre is open. It avoids every fixed flat test and in particular every mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev J (B : Type) [CommRing B] [IsLocalRing B] (A : Type) [CommRing A] [Algebra B A] :=
  (IsLocalRing.maximalIdeal B).map (algebraMap B A)

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)
    {A : Type} [CommRing A] [Algebra B A] [Module.Flat B A]

namespace ActualSocleAffineLift

variable {X : Scheme.{0}} {a : X ⟶ X} {j : Spec (CommRingCat.of A) ⟶ X}
    [IsOpenImmersion j] (L : ActualSocleAffineLift x a j)
    (z t : A) (ht : Ideal.Quotient.mk (J B A) t = L.displacement x hx hm hk z)

include ht in
/-- At a point coming from any flat affine test fixed by the original arrow,
every coefficient of the closed-fibre displacement has zero residue. -/
theorem mem_prime_of_fixed_test {C : Type} [CommRing C] [Algebra B C] [Module.Flat B C]
    (k : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of A))
    (hk' : k ≫ Spec.algebraMap B A = Spec.algebraMap B C)
    (he : (k ≫ j) ≫ a = k ≫ j) (w : PrimeSpectrum C) :
    t ∈ (k w : PrimeSpectrum A).asIdeal := by
  let u := actualAffineOverAlgHom k hk'
  let v := Spec.map (CommRingCat.ofHom u.toRingHom)
  have hv : v = k := actualAffineOverAlgHom_specMap k hk'
  have h : v ≫ Spec.map (CommRingCat.ofHom L.f.toRingHom) = v := by
    apply (cancel_mono j).mp
    rw [Category.assoc, L.chart_eq, hv, ← Category.assoc, he]
  unfold v at h
  rw [← Spec.map_comp] at h
  have he' : u (L.f z) = u z := ConcreteCategory.congr_hom (Spec.map_injective h) z
  have hz : t * algebraMap B A x = L.f z - z := by
    rw [← actualSocleFibreEquiv_apply A x hx hk t, ht, displacement,
      actualSocleDisplacement_spec]
  have hu : u t ∈ J B C := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (actualSocleFibreEquiv C x hx hk).injective
    apply Subtype.ext
    rw [actualSocleFibreEquiv_apply, ← u.commutes x, ← map_mul, hz, map_sub,
      he', sub_self, map_zero]
    rfl
  have hle : J B C ≤ w.asIdeal := by
    apply Ideal.map_le_iff_le_comap.mpr
    rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal B]
    exact nilradical_le_prime _
  rw [← hv]
  exact hle hu

include ht in
/-- The displacement is zero at every marked point on this chart. -/
theorem mem_prime_of_fixed_section
    (p : X ⟶ Spec (CommRingCat.of B)) (hj : j ≫ p = Spec.algebraMap B A)
    (m : Spec (CommRingCat.of B) ⟶ X) (hmp : m ≫ p = 𝟙 _) (he : m ≫ a = m)
    (P : PrimeSpectrum A) (hP : j P ∈ Set.range m) : t ∈ P.asIdeal := by
  obtain ⟨w, hw⟩ := hP
  have hs : Set.range m ⊆ Set.range j := by
    rintro _ ⟨v, rfl⟩
    have hv : v = w := @Subsingleton.elim (PrimeSpectrum B)
      (Ring.KrullDimLE.subsingleton_primeSpectrum B) v w
    exact ⟨P, hw.symm.trans (congrArg m hv.symm)⟩
  let k := IsOpenImmersion.lift j m hs
  have hf : k ≫ j = m := IsOpenImmersion.lift_fac _ _ _
  have hk' : k ≫ Spec.algebraMap B A = Spec.algebraMap B B := by
    rw [← hj, ← Category.assoc, hf, hmp]
    exact (Spec.map_id _).symm
  have e : k w = P := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hf, hw]
  rw [← e]
  exact L.mem_prime_of_fixed_test x hx hm hk z t ht k hk' (by rw [hf, he]) w

end ActualSocleAffineLift

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n)
    (a : F ⟶ F) {j : Spec (CommRingCat.of A) ⟶ F.prestable.curve} [IsOpenImmersion j]
    (hj : j ≫ F.prestable.projection = Spec.algebraMap B A)
    (L : ActualSocleAffineLift x a.iso.hom j)

include hj in
/-- A nonzero displacement is visible on a nonempty basic open of the actual
curve chart. The basic open is disjoint from all the marks. -/
theorem actualStableMarked_nonzero_socleOpen (hne : L.displacement x hx hm hk ≠ 0) :
    ∃ z t : A, Ideal.Quotient.mk (J B A) t = L.displacement x hx hm hk z ∧
      (Set.Nonempty (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A))) ∧
      ∀ P ∈ PrimeSpectrum.basicOpen t, ∀ i, j P ∉ Set.range (F.prestable.marks i) := by
  obtain ⟨z, hz⟩ : ∃ z : A, L.displacement x hx hm hk z ≠ 0 := by
    by_contra! H
    exact hne (Derivation.ext fun z => H z)
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (L.displacement x hx hm hk z)
  refine ⟨z, t, ht, ?_, ?_⟩
  · let _ : Flat F.prestable.projection := F.prestable.flat
    let _ : GeometricallyReduced F.prestable.projection := F.prestable.reduced
    let _ : _root_.IsReduced (A ⧸ J B A) :=
      actualAffinePrimeSpecialization_reduced (A := A) F.prestable.projection
        (𝟙 (Spec (CommRingCat.of B))) j ((Category.comp_id _).trans hj.symm)
        ⟨IsLocalRing.maximalIdeal B, inferInstance⟩
    by_contra H
    apply hz
    rw [← ht, ← isNilpotent_iff_eq_zero, nilpotent_iff_mem_prime]
    intro I hI
    by_contra h
    exact H ⟨PrimeSpectrum.comap (Ideal.Quotient.mk (J B A)) ⟨I, hI⟩, h⟩
  · intro P hP i hi
    exact hP (L.mem_prime_of_fixed_section x hx hm hk z t ht F.prestable.projection hj
      (F.prestable.marks i) (F.prestable.section_eq i) (a.marks i) P hi)

end WP.AlgebraicGeometry.MarkedCurves
