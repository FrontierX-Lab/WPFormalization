import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! The actual components through a point with an integral stalk are
determined by the single minimal prime of that stalk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem affineComponent_vanishingIdeal_eq_localizationKernel {R : Type} [CommRing R]
    (p : PrimeSpectrum R) [IsDomain (Localization.AtPrime p.asIdeal)]
    (Z : Set (PrimeSpectrum R)) (hZ : Z ∈ irreducibleComponents (PrimeSpectrum R))
    (hpZ : p ∈ Z) :
    PrimeSpectrum.vanishingIdeal Z =
      RingHom.ker (algebraMap R (Localization.AtPrime p.asIdeal)) := by
  let T := Localization.AtPrime p.asIdeal
  let I := PrimeSpectrum.vanishingIdeal Z
  have hI : I ∈ minimalPrimes R := by
    apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
    rw [(isClosed_of_mem_irreducibleComponents _ hZ).closure_eq]
    exact hZ
  have hle : I ≤ p.asIdeal := by
    intro a ha
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha p hpZ
  have hDis : Disjoint (p.asIdeal.primeCompl : Set R) (I : Set R) :=
    Set.disjoint_left.mpr fun _ hnp hi => hnp (hle hi)
  have hUnder : (I.map (algebraMap R T)).under R = I :=
    IsLocalization.under_map_of_isPrime_disjoint p.asIdeal.primeCompl T hI.isPrime hDis
  have hMin : I.map (algebraMap R T) ∈ minimalPrimes T := by
    have he := IsLocalization.minimalPrimes_map p.asIdeal.primeCompl T (⊥ : Ideal R)
    rw [Ideal.map_bot] at he
    change I.map (algebraMap R T) ∈ (⊥ : Ideal T).minimalPrimes
    rw [he]
    change (I.map (algebraMap R T)).under R ∈ minimalPrimes R
    rwa [hUnder]
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hMin
  exact hUnder.symm.trans (congrArg (Ideal.under R) hMin)

private theorem affine_uniqueComponent_of_integralStalk {R : CommRingCat.{0}}
    (p : Spec R) [IsDomain ((Spec R).presheaf.stalk p)]
    (Z W : Set ↥(Spec R)) (hZ : Z ∈ irreducibleComponents (Spec R))
    (hW : W ∈ irreducibleComponents (Spec R)) (hpZ : p ∈ Z) (hpW : p ∈ W) : Z = W := by
  let e := (Spec.stalkIso R p).commRingCatIsoToRingEquiv.symm
  let : IsDomain (Localization.AtPrime p.asIdeal) := e.injective.isDomain e.toRingHom
  have heq := (affineComponent_vanishingIdeal_eq_localizationKernel p Z hZ hpZ).trans
    (affineComponent_vanishingIdeal_eq_localizationKernel p W hW hpW).symm
  rw [← (isClosed_of_mem_irreducibleComponents _ hZ).closure_eq,
    ← (isClosed_of_mem_irreducibleComponents _ hW).closure_eq,
    ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, heq]

/-- If the original stalk is a domain, at most one actual irreducible
component of the original scheme passes through that point. -/
theorem actual_uniqueComponent_of_integralStalk {X : Scheme.{0}} (x : X)
    [IsDomain (X.presheaf.stalk x)] (Z W : Set X)
    (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    (hxZ : x ∈ Z) (hxW : x ∈ W) : Z = W := by
  let U := X.affineOpenCover
  obtain ⟨j, y, hy⟩ := U.openCover.exists_eq x
  let f := U.f j
  have hf : f y = x := hy
  let : IsDomain (X.presheaf.stalk (f y)) :=
    hf.symm ▸ inferInstanceAs (IsDomain (X.presheaf.stalk x))
  let e := (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm
  let : IsDomain ((Spec (U.X j)).presheaf.stalk y) := e.injective.isDomain e.toRingHom
  have hyZ : y ∈ f ⁻¹' Z := show f y ∈ Z from hf.symm ▸ hxZ
  have hyW : y ∈ f ⁻¹' W := show f y ∈ W from hf.symm ▸ hxW
  have hZ' : f ⁻¹' Z ∈ irreducibleComponents (Spec (U.X j)) :=
    preimage_mem_irreducibleComponents hZ f.isOpenEmbedding ⟨x, hxZ, y, hf⟩
  have hW' : f ⁻¹' W ∈ irreducibleComponents (Spec (U.X j)) :=
    preimage_mem_irreducibleComponents hW f.isOpenEmbedding ⟨x, hxW, y, hf⟩
  have hEq := affine_uniqueComponent_of_integralStalk y _ _ hZ' hW' hyZ hyW
  calc
    Z = closure (f '' f ⁻¹' Z) :=
      (closure_image_preimage_of_isPreirreducible f f.isOpenEmbedding.isOpenMap Z ⟨y, hyZ⟩ hZ.1.2
        (isClosed_of_mem_irreducibleComponents _ hZ)).symm
    _ = closure (f '' f ⁻¹' W) := congrArg (fun A => closure (f '' A)) hEq
    _ = W := closure_image_preimage_of_isPreirreducible f f.isOpenEmbedding.isOpenMap W
      ⟨y, hyW⟩ hW.1.2 (isClosed_of_mem_irreducibleComponents _ hW)

/-- An actual component contained in an embedded subspace stays a
component when restricted to that subspace. -/
theorem component_preimage_of_embedding {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Topology.IsEmbedding f) (Z : Set B)
    (hZ : Z ∈ irreducibleComponents B) (h : Z ⊆ Set.range f) :
    f ⁻¹' Z ∈ irreducibleComponents A := by
  let e := hf.homeomorphOfSubsetRange h
  let : IrreducibleSpace Z := Subtype.irreducibleSpace hZ.1
  let : IrreducibleSpace (f ⁻¹' Z) := e.irreducibleSpace_iff.mpr inferInstance
  refine ⟨IsIrreducible.of_subtype, fun V hV hsub => ?_⟩
  have hIm : f '' f ⁻¹' Z = Z := Set.image_preimage_eq_of_subset h
  have hMap := hZ.2 (hV.image f hf.continuous.continuousOn) (hIm ▸ Set.image_mono hsub)
  exact Set.image_subset_iff.mp hMap

end WP.AlgebraicGeometry.MarkedCurves
