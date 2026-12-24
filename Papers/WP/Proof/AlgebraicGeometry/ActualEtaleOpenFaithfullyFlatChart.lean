import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedTensorPullback
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! An actual étale chart is faithfully flat on a principal open in its image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry

/-- Every point in the actual affine étale image has an original principal
neighbourhood where the tensor pullback is faithfully flat and its original
upper edge is étale. -/
theorem actualEtaleAffineChart_faithfullyFlatAt
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (p : PrimeSpectrum B) :
    ∃ d : A, d ∉ p.asIdeal.comap (algebraMap A B) ∧
      let C := Localization.Away d
      let T := C ⊗[A] B
      Module.FaithfullyFlat C T ∧ Algebra.Etale C T ∧
        (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B)).toRingHom.Etale := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hOpen : IsOpen (Set.range g) := by
    rw [← Set.image_univ]
    exact g.isOpenMap _ isOpen_univ
  have hp : g p ∈ Set.range g := ⟨p, rfl⟩
  obtain ⟨_, ⟨d, rfl⟩, hd, hD⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hOpen
  refine ⟨d, hd, ?_⟩
  let C := Localization.Away d
  let T := C ⊗[A] B
  let v := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let e := MarkedCurves.actualAffineMarkedTensorPullbackIso (R := A) (A := B) (B := C)
  let j := Spec.map (CommRingCat.ofHom (algebraMap C T))
  let k := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B)).toRingHom)
  let : Etale v := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have he₁ : e.hom ≫ k = pullback.fst g v := MarkedCurves.actualAffineMarkedTensorPullbackIso_fst
  have he₂ : e.hom ≫ j = pullback.snd g v := MarkedCurves.actualAffineMarkedTensorPullbackIso_snd
  have hJ : Etale j := by
    apply (MorphismProperty.cancel_left_of_respectsIso (@Etale) e.hom j).mp
    rw [he₂]
    exact inferInstanceAs (Etale (pullback.snd g v))
  have hK : Etale k := by
    apply (MorphismProperty.cancel_left_of_respectsIso (@Etale) e.hom k).mp
    rw [he₁]
    exact inferInstanceAs (Etale (pullback.fst g v))
  let : Algebra.Etale C T := RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hJ)
  have hSurj : Function.Surjective (PrimeSpectrum.comap (algebraMap C T)) := by
    intro x
    have hx : v x ∈ (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum A)) := by
      rw [← PrimeSpectrum.localization_away_comap_range C d]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hD hx
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := v) y x hy
    refine ⟨e.hom z, ?_⟩
    change (e.hom ≫ j) z = x
    rwa [he₂]
  exact ⟨Module.FaithfullyFlat.of_comap_surjective hSurj, inferInstance,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp hK⟩

end WP.AlgebraicGeometry
