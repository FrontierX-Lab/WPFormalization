import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedPrestableFamilyAtGenericOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCoefficientConstructibleCover

/-! A constructible stratum of complete prestable fibres through each point
in the image of a marked finite-coefficient model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S (A : Type) [CommRing A] := Spec (CommRingCat.of A)

variable {A : Type} [CommRing A] {X : Scheme.{0}}

/-- Every field point over the given prime has all the prestable field
conditions, including constants and native genus. -/
def actualPrestableModelFieldLocus (p : X ⟶ S A) (g : ℕ) : Set (PrimeSpectrum A) :=
  {x | ∀ (E : Type) [Field E] (z : S E ⟶ S A), z (IsLocalRing.closedPoint E) = x →
    Nonempty (PrestableFieldFibre (pullback.snd p z) g)}

private theorem actualFieldPoint_lift_to_quotient {E : Type} [Field E]
    (x : PrimeSpectrum A) (z : S E ⟶ S A)
    (h : z (IsLocalRing.closedPoint E) ∈ PrimeSpectrum.zeroLocus (x.asIdeal : Set A)) :
    ∃ w : S E ⟶ S (A ⧸ x.asIdeal),
      w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) = z := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  have hKer : ∀ a ∈ x.asIdeal, φ.hom a = 0 := by
    intro a ha
    have H := (PrimeSpectrum.mem_zeroLocus _ _).mp h ha
    change φ.hom a ∈ IsLocalRing.maximalIdeal E at H
    rw [IsLocalRing.maximalIdeal_eq_bot] at H
    exact H
  let r := Ideal.Quotient.lift x.asIdeal φ.hom hKer
  refine ⟨Spec.map (CommRingCat.ofHom r), ?_⟩
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  rfl

set_option maxHeartbeats 1850000 in
-- Compare the actual geometric generic point of the prime closure with its original image.
private theorem exists_prestableOnPrimeClosure
    [IsNoetherianRing A] {T : Scheme.{0}} {g n : ℕ}
    (b : S A ⟶ S ℂ) (F : StableMarkedCurveFamily T g n)
    (q : T ⟶ S A) (p : X ⟶ S A) [IsProper p] [Flat p] (hp : HasActualNodalFieldFibres p)
    (e : F.prestable.curve ≅ pullback q p) (he : e.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : S A ⟶ X) (hm : m ≫ p = 𝟙 _) (x : PrimeSpectrum A) (hx : x ∈ Set.range q) :
    let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal))
    ∃ W : (S (A ⧸ x.asIdeal)).Opens, (⊥ : PrimeSpectrum (A ⧸ x.asIdeal)) ∈ W ∧
      ∀ (E : Type) [Field E] (w : S E ⟶ S (A ⧸ x.asIdeal)),
        w (IsLocalRing.closedPoint E) ∈ W →
          Nonempty (PrestableFieldFibre (pullback.snd p (w ≫ π)) g) := by
  let I := x.asIdeal
  let : I.IsPrime := x.isPrime
  let B := A ⧸ I
  let k := I.ResidueField
  let L := AlgebraicClosure k
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let l := Spec.algebraMap B L
  let p' := pullback.fst π p
  let : IsProper p' := inferInstanceAs (IsProper (pullback.fst π p))
  let : Flat p' := inferInstanceAs (Flat (pullback.fst π p))
  let m' := pullback.lift (𝟙 (S B)) (π ≫ m) (by simp [Category.assoc, hm] :
    𝟙 (S B) ≫ π = (π ≫ m) ≫ p)
  have hm' : m' ≫ p' = 𝟙 _ := pullback.lift_fst _ _ _
  have hi : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B k L]
    exact (algebraMap k L).injective.comp (IsFractionRing.injective B k)
  have hl : l (IsLocalRing.closedPoint L) = (⊥ : PrimeSpectrum B) := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap B L) (IsLocalRing.maximalIdeal L) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hi]
  have hπ : π (⊥ : PrimeSpectrum B) = x := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk I) ⊥ = I
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hy : (l ≫ π) (IsLocalRing.closedPoint L) ∈ Set.range q := by
    change π (l (IsLocalRing.closedPoint L)) ∈ _
    rwa [hl, hπ]
  let H {E : Type} [Field E] (w : S E ⟶ S B) :=
    (IsPullback.of_hasPullback p' w).paste_horiz (IsPullback.of_hasPullback π p).flip
  obtain ⟨G⟩ := (actualStableScalarModel_prestableFieldFibre_at_image F q p hp e he
    (l ≫ π) hy).2
  let G' : PrestableFieldFibre (pullback.snd p' l) g :=
    prestableFieldFibre_of_iso G (H l).isoPullback (H l).isoPullback_hom_snd
  let G'' : PrestableFieldFibre (pullback.fst l p') g :=
    prestableFieldFibre_of_iso G' (pullbackSymmetry l p') (pullbackSymmetry_hom_comp_snd _ _)
  obtain ⟨W, hW, hG⟩ := exists_actualProperFlatMarkedGeneric_prestableOpen
    B k L (π ≫ b) p' (actualNodalFieldFibres_pullback_fst p π hp) m' hm' G''
  exact ⟨W, hW, fun E _ w hw => ⟨prestableFieldFibre_of_iso (hG E w hw).some
    (H w).isoPullback.symm (H w).isoPullback_inv_snd⟩⟩

/-- A constructible neighbourhood within the closure of each original
image point consists entirely of prestable field fibres of the specified genus. -/
theorem exists_actualPrestableModel_constructibleStratum
    [IsNoetherianRing A] {T : Scheme.{0}} {g n : ℕ}
    (b : S A ⟶ S ℂ) (F : StableMarkedCurveFamily T g n)
    (q : T ⟶ S A) (p : X ⟶ S A) [IsProper p] [Flat p] (hp : HasActualNodalFieldFibres p)
    (e : F.prestable.curve ≅ pullback q p) (he : e.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : S A ⟶ X) (hm : m ≫ p = 𝟙 _) (x : PrimeSpectrum A) (hx : x ∈ Set.range q) :
    ∃ W : Set (PrimeSpectrum A), IsConstructible W ∧ x ∈ W ∧
      W ⊆ actualPrestableModelFieldLocus p g := by
  let I := x.asIdeal
  let B := A ⧸ I
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨V, hV, good⟩ := exists_prestableOnPrimeClosure b F q p hp e he m hm x hx
  obtain ⟨_, ⟨d, rfl⟩, hd, hSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hV V.isOpen
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective d
  have hNZ : a ∉ I := by
    intro h
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hd
    exact ha.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let W := PrimeSpectrum.zeroLocus (I : Set A) ∩ (PrimeSpectrum.basicOpen a : Set _)
  have hCW : IsConstructible W := by
    apply IsConstructible.inter _ (PrimeSpectrum.isConstructible_basicOpen (f := a))
    rw [← isConstructible_compl]
    exact IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
      (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (Ideal.fg_of_isNoetherianRing I))
  refine ⟨W, hCW, ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.Subset.refl _),
    (PrimeSpectrum.mem_basicOpen _ _).mpr hNZ⟩, ?_⟩
  intro y hy E _ z hz
  subst y
  obtain ⟨w, hw⟩ := actualFieldPoint_lift_to_quotient x z hy.1
  have hMem : w (IsLocalRing.closedPoint E) ∈ V := by
    apply hSub
    rw [← ha]
    change π (w (IsLocalRing.closedPoint E)) ∈ PrimeSpectrum.basicOpen a
    change (w ≫ π) (IsLocalRing.closedPoint E) ∈ _
    rw [hw]
    exact hy.2
  exact hw ▸ good E w hMem

end WP.AlgebraicGeometry.MarkedCurves
