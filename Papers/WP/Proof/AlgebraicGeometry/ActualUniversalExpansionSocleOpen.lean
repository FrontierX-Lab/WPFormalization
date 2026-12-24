import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionSocleKernel

/-! The entire nonzero basic open of a kernel displacement lies over the
chosen section. This holds on the actual Artin test and before taking any
algebraic closure of its residue field. -/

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
/-- The coefficient of any infinitesimal displacement vanishes at each point
of a fixed open. This uses flat affine neighbourhoods of that point. -/
theorem mem_prime_of_fixed_open (U : X.Opens)
    (hU : ∀ {W : Scheme.{0}} (k : W ⟶ X), (∀ w, k w ∈ U) → k ≫ a = k)
    (P : PrimeSpectrum A) (hP : j P ∈ U) : t ∈ P.asIdeal := by
  let M := Spec (CommRingCat.of A)
  obtain ⟨_, ⟨V, hV, rfl⟩, hPV, hVU : V ≤ j ⁻¹ᵁ U⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open (show P ∈ j ⁻¹ᵁ U from hP)
      (j ⁻¹ᵁ U).isOpen
  obtain ⟨w, hw⟩ : P ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hPV
  let C := Γ(M, V)
  let k := hV.fromSpec
  let _ : Algebra B C := (Spec.preimage (k ≫ Spec.algebraMap B A)).hom.toAlgebra
  have hf : k ≫ Spec.algebraMap B A = Spec.algebraMap B C :=
    (Spec.map_preimage (k ≫ Spec.algebraMap B A)).symm
  let _ : Flat (Spec.algebraMap B A) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat B A)))
  have hflat : Flat (Spec.algebraMap B C) := by rw [← hf]; infer_instance
  let _ : Module.Flat B C := (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat
  have he : (k ≫ j) ≫ a = k ≫ j := by
    apply hU
    intro v
    apply hVU
    change k v ∈ (V : Set M)
    rw [← hV.range_fromSpec]
    exact ⟨v, rfl⟩
  rw [← hw]
  exact L.mem_prime_of_fixed_test (C := C) x hx hm hk z t ht k hf he w

end ActualSocleAffineLift

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev u := (E F s).prestable.projection
private abbrev c := actualUniversalExpansionToOriginal F s

variable (a : E F s ⟶ E F s) (ha : a.iso.hom ≫ c F s = c F s)

private abbrev G {T : Scheme.{0}} (y : T ⟶ S) := cartesianStableFamily (E F s) y
private abbrev b {T : Scheme.{0}} (y : T ⟶ S) := (cartesianStableFamilyFunctor y).map a
private abbrev r {T : Scheme.{0}} (y : T ⟶ S) := pullback.fst (u F s) y
private abbrev C {T : Scheme.{0}} (y : T ⟶ S) := actualUniversalExpansionBaseChange F s hs y
private abbrev m {T : Scheme.{0}} (y : T ⟶ S) :=
  actualContractionBaseChangedMark F.prestable.projection s hs y

include ha in
/-- On every Artin test the nonzero locus of a kernel displacement is
contained in the actual exceptional fibre and misses the new mark. -/
theorem actualUniversalExpansion_socleOpen (y : Spec (CommRingCat.of B) ⟶ S)
    {j : Spec (CommRingCat.of A) ⟶ (G F s y).prestable.curve} [IsOpenImmersion j]
    (hj : j ≫ (G F s y).prestable.projection = Spec.algebraMap B A)
    (L : ActualSocleAffineLift x (b F s a y).iso.hom j)
    (hne : L.displacement x hx hm hk ≠ 0) :
    ∃ z t : A, Ideal.Quotient.mk (J B A) t = L.displacement x hx hm hk z ∧
      (Set.Nonempty (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A))) ∧
      ∀ P ∈ PrimeSpectrum.basicOpen t,
        C F s hs y (j P) ∈ Set.range (m F s hs y) ∧
        j P ∉ Set.range ((G F s y).prestable.marks 0) := by
  obtain ⟨z, t, ht, ho, hn⟩ := actualStableMarked_nonzero_socleOpen x hx hm hk
    (G F s y) (b F s a y) hj L hne
  refine ⟨z, t, ht, ho, fun P hp => ⟨?_, hn P hp 0⟩⟩
  let p := F.prestable.projection
  let _ : IsProper p := F.prestable.proper
  let _ : IsClosedImmersion (s ≫ p) := by rw [show s ≫ p = 𝟙 S from hs]; infer_instance
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp s p
  have h₁ := actualContractionBaseChangedMark_mem_support_iff p s hs y (C F s hs y (j P))
  rw [Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq] at h₁
  apply h₁.mp
  rw [← Scheme.Hom.comp_apply,
    show C F s hs y ≫ pullback.fst p y = r F s y ≫ c F s from pullback.lift_fst _ _ _]
  let V : F.prestable.curve.Opens :=
    ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let U := (r F s y ≫ c F s) ⁻¹ᵁ V
  by_contra h
  apply hp
  apply L.mem_prime_of_fixed_open x hx hm hk z t ht U _ P h
  intro W k hk'
  exact actualUniversalExpansion_kernel_pulled_fixed_off_section F s hs a ha y k hk'

end WP.AlgebraicGeometry.MarkedCurves
