import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientSmoothAffineModels
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.Topology.Spectral.ConstructibleTopology

/-! A constructible covering condition on the actual base holds over one
finite coefficient stage, by finitely many polynomial ideal witnesses. -/

noncomputable section
set_option autoImplicit false

open TopologicalSpace Topology PrimeSpectrum
open scoped Topology BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem zeroLocus_patchOpen {A : Type} [CommRing A] {S : Set A}
    (hS : S.Finite) : IsOpen[constructibleTopology (PrimeSpectrum A)] (zeroLocus S) := by
  have hC := QuasiSeparatedSpace.isRetrocompact_iff_isCompact (isClosed_zeroLocus S).isOpen_compl
  exact IsCompact.isOpen_constructibleTopology_of_isClosed
    (hC.mp (isRetrocompact_zeroLocus_compl hS)) (isClosed_zeroLocus S)

private theorem basicConstructible_patchOpen {A : Type} [CommRing A]
    (C : BasicConstructibleSetData A) :
    IsOpen[constructibleTopology (PrimeSpectrum A)] C.toSet := by
  have hC := QuasiSeparatedSpace.isRetrocompact_iff_isCompact
    (isClosed_zeroLocus ({C.f} : Set A)).isOpen_compl
  have hCompact := hC.mp (isRetrocompact_zeroLocus_compl (Set.finite_singleton C.f))
  exact @IsOpen.inter (PrimeSpectrum A) (constructibleTopology _) _ _
    (zeroLocus_patchOpen (Set.finite_range C.g))
    (hCompact.isOpen_constructibleTopology_of_isOpen (isClosed_zeroLocus _).isOpen_compl)

private theorem constructible_pullback_patchOpen {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) {U : Set (PrimeSpectrum A)} (hU : IsConstructible U) :
    IsOpen[constructibleTopology (PrimeSpectrum R)] (comap f ⁻¹' U) := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.mpr hU
  rw [← ConstructibleSetData.toSet_map]
  change IsOpen[constructibleTopology (PrimeSpectrum R)]
    (⋃ C ∈ S.map f, C.toSet)
  apply @isOpen_iUnion (PrimeSpectrum R) _ (constructibleTopology _) _
  intro C
  apply @isOpen_iUnion (PrimeSpectrum R) _ (constructibleTopology _) _
  intro _
  exact basicConstructible_patchOpen C

/-- Constructible neighbourhoods of every image point of the original
affine base have a finite subcover of its actual image. -/
theorem exists_finset_constructibleImageCover {A R ι : Type}
    [CommRing A] [CommRing R] (f : A →+* R) (U : ι → Set (PrimeSpectrum A))
    (hU : ∀ i, IsConstructible (U i))
    (hCover : ∀ x : PrimeSpectrum R, ∃ i, comap f x ∈ U i) :
    ∃ s : Finset ι, ∀ x : PrimeSpectrum R, ∃ i ∈ s, comap f x ∈ U i := by
  let T := WithConstructibleTopology (PrimeSpectrum R)
  let : CompactSpace T :=
    inferInstanceAs (CompactSpace (WithConstructibleTopology (PrimeSpectrum R)))
  let V (i : ι) : Set T := WithTopology.ofTopology ⁻¹' (comap f ⁻¹' U i)
  have hV (i : ι) : IsOpen (V i) := by
    apply WithConstructibleTopology.isOpen_iff.mpr
    change IsOpen[constructibleTopology (PrimeSpectrum R)] (comap f ⁻¹' U i)
    exact constructible_pullback_patchOpen f (hU i)
  have hTV : (Set.univ : Set T) ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨i, hx⟩ := hCover (WithTopology.ofTopology x)
    exact Set.mem_iUnion.mpr ⟨i,hx⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hV hTV
  refine ⟨s, fun x => ?_⟩
  have hx := hs (Set.mem_univ (WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) x))
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨his,hx'⟩ := Set.mem_iUnion.mp hi
  exact ⟨i,his,hx'⟩

/-- If each image point has a constructible neighbourhood on which an
arbitrary property holds, one constructible subset supports the property
and contains the entire original affine image. -/
theorem exists_constructibleImageCover {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (Good : PrimeSpectrum A → Prop)
    (h : ∀ x : PrimeSpectrum R, ∃ U : Set (PrimeSpectrum A),
      IsConstructible U ∧ comap f x ∈ U ∧ ∀ y ∈ U, Good y) :
    ∃ U : Set (PrimeSpectrum A), IsConstructible U ∧
      (∀ x : PrimeSpectrum R, comap f x ∈ U) ∧ ∀ y ∈ U, Good y := by
  classical
  choose U hU hmem hGood using h
  obtain ⟨s,hs⟩ := exists_finset_constructibleImageCover f U hU (fun x => ⟨x,hmem x⟩)
  refine ⟨⋃ i ∈ s, U i, IsConstructible.biUnion s.finite_toSet (fun i _ => hU i), ?_, ?_⟩
  · intro x
    obtain ⟨i,hi,hx⟩ := hs x
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi,hx⟩⟩
  · intro y hy
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hy
    exact hGood i y hi

/-- A basic constructible condition is impossible exactly when a power of
its inverted coefficient belongs to the ideal of its vanishing coefficients. -/
theorem actualBasicConstructibleEmpty_iff_relation {A : Type} [CommRing A]
    (C : BasicConstructibleSetData A) :
    C.toSet = ∅ ↔ ∃ (n : ℕ) (a : Fin C.n → A), (∑ i, a i * C.g i) = C.f ^ n := by
  change zeroLocus (Set.range C.g) \ zeroLocus {C.f} = ∅ ↔ _
  rw [Set.sdiff_eq_empty, ← zeroLocus_span (Set.range C.g), ← zeroLocus_span {C.f},
    zeroLocus_subset_zeroLocus_iff, Ideal.span_le, Set.singleton_subset_iff]
  change (∃ n : ℕ, C.f ^ n ∈ Ideal.span (Set.range C.g)) ↔ _
  simp only [Ideal.mem_span_range_iff_exists_fun]

section FiniteStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private abbrev A (s : Finset R) := affineFiniteCoefficientAlgebra K R s

private abbrev transition {s t : Finset R} (h : s ⊆ t) : A K R s →+* A K R t :=
  (Subalgebra.inclusion (Algebra.adjoin_mono (show (↑s : Set R) ⊆ ↑t from h))).toRingHom

set_option maxHeartbeats 850000 in
-- Transport the finite coefficient relations through the literal nested subalgebras.
/-- If a constructible subset of an actual finite stage contains the image
of the original base, one later actual finite stage maps wholly into it. -/
theorem exists_actualFiniteCoefficientStage_constructibleCover (s : Finset R)
    (U : Set (PrimeSpectrum (A K R s))) (hU : IsConstructible U)
    (hImage : ∀ x : PrimeSpectrum R, comap (algebraMap (A K R s) R) x ∈ U) :
    ∃ (t : Finset R) (hst : s ⊆ t), ∀ x : PrimeSpectrum (A K R t),
      comap (transition K R hst) x ∈ U := by
  classical
  let f := algebraMap (A K R s) R
  obtain ⟨S, hS⟩ := exists_constructibleSetData_iff.mpr hU.compl
  have hEmpty : (S.map f).toSet = ∅ := by
    rw [ConstructibleSetData.toSet_map, hS]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx (hImage x)
  have hPiece (d : S) : (d.1.map f).toSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hm : d.1.map f ∈ S.map f := Finset.mem_image_of_mem _ d.2
    have hAll : x ∈ (S.map f).toSet := Set.mem_iUnion₂.mpr ⟨_,hm,hx⟩
    rw [hEmpty] at hAll
    exact hAll
  choose n a ha using fun d : S => (actualBasicConstructibleEmpty_iff_relation
    (d.1.map f)).mp (hPiece d)
  let Z : Finset R := Finset.univ.image (fun x : Σ d : S, Fin d.1.n => a x.1 x.2)
  let t : Finset R := s ∪ Z
  have hst : s ⊆ t := Finset.subset_union_left
  let g := transition K R hst
  let b (d : S) (j : Fin d.1.n) : A K R t := ⟨a d j, Algebra.subset_adjoin (by
    change a d j ∈ t
    apply Finset.mem_union.mpr
    refine Or.inr (Finset.mem_image.mpr ?_)
    exact ⟨(⟨d,j⟩ : Σ d : S, Fin d.1.n), Finset.mem_univ _, rfl⟩)⟩
  have hb (d : S) : (d.1.map g).toSet = ∅ := by
    apply (actualBasicConstructibleEmpty_iff_relation _).mpr
    refine ⟨n d, b d, ?_⟩
    apply (show Function.Injective (algebraMap (A K R t) R) from Subtype.val_injective)
    simp only [map_sum, map_mul, map_pow]
    exact ha d
  have htEmpty : (S.map g).toSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨d,hd,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨d',hd',rfl⟩ := Finset.mem_image.mp hd
    exact (Set.eq_empty_iff_forall_notMem.mp (hb ⟨d',hd'⟩)) x hx
  refine ⟨t,hst,fun x => ?_⟩
  rw [ConstructibleSetData.toSet_map, hS] at htEmpty
  by_contra hn
  have hx : x ∈ comap g ⁻¹' Uᶜ := hn
  rw [htEmpty] at hx
  exact hx

end FiniteStage

end WP.AlgebraicGeometry.MarkedCurves
