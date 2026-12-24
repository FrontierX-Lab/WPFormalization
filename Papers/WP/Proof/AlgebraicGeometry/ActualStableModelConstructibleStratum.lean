import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStableOpen

/-! Constructible strata of stable pointed fibres through points of the
original coefficient image, by spreading on each integral prime closure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S (A : Type) [CommRing A] := Spec (CommRingCat.of A)

variable {A : Type} [CommRing A]

/-- The geometric stability locus of the actual prestable coefficient model,
defined by all geometric field tests over each original prime. -/
def actualStableModelFieldLocus {g m : ℕ} (G : PointedPrestableFamily (S A) g m) :
    Set (PrimeSpectrum A) :=
  {x | ∀ (E : Type) [Field E] [IsAlgClosed E] (z : S E ⟶ S A),
    z (IsLocalRing.closedPoint E) = x → ActualFibreFinite G z}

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

set_option maxHeartbeats 1900000 in
-- Use the fraction field of the prime quotient, retaining the original ordered sections.
/-- The actual geometric stability locus contains a constructible neighbourhood
within the prime closure of every point in the image of the stable family. -/
theorem exists_actualStableModel_constructibleStratum
    [IsNoetherianRing A] [Algebra ℂ A] {T : Scheme.{0}} {g m : ℕ}
    (hOpen : ActualGenericStableOpen g m)
    (F : StableMarkedCurveFamily T g m) (q : T ⟶ S A)
    (G : PointedPrestableFamily (S A) g m)
    (E : F.prestable.curve ≅ pullback q G.projection)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (hRead : ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = q ≫ G.marks j)
    (x : PrimeSpectrum A) (hx : x ∈ Set.range q) :
    ∃ W : Set (PrimeSpectrum A), IsConstructible W ∧ x ∈ W ∧ W ⊆ actualStableModelFieldLocus G := by
  let I := x.asIdeal
  let : I.IsPrime := x.isPrime
  let B := A ⧸ I
  let K := FractionRing B
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let t := Spec.algebraMap B K
  let H := cartesianPrestableFamily G π
  have ht : t (IsLocalRing.closedPoint K) = (⊥ : PrimeSpectrum B) := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap B K) (IsLocalRing.maximalIdeal K) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot,
      Ideal.comap_bot_of_injective _ (IsFractionRing.injective B K)]
  have hπ : π (⊥ : PrimeSpectrum B) = x := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk I) ⊥ = I
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hStable : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily H t) := by
    intro L _ _ z
    apply (actualFibreFinite_cartesian_iff H t z).mpr
    apply (actualFibreFinite_cartesian_iff G π (z ≫ t)).mpr
    have hy : ((z ≫ t) ≫ π) (IsLocalRing.closedPoint L) ∈ Set.range q := by
      change π (t (z (IsLocalRing.closedPoint L))) ∈ Set.range q
      rwa [Subsingleton.elim (z (IsLocalRing.closedPoint L)) (IsLocalRing.closedPoint K), ht, hπ]
    exact actualStableScalarModel_finiteMarkedAutomorphisms_at_image F q G.projection E hE
      G.marks G.section_eq hRead _ hy
  obtain ⟨d, hd, hGood⟩ := hOpen B H hStable
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective d
  have hNZ : a ∉ I := by
    intro h
    exact hd (ha.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  let W := PrimeSpectrum.zeroLocus (I : Set A) ∩ (PrimeSpectrum.basicOpen a : Set _)
  have hCW : IsConstructible W := by
    apply IsConstructible.inter _ (PrimeSpectrum.isConstructible_basicOpen (f := a))
    rw [← isConstructible_compl]
    exact IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
      (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (Ideal.fg_of_isNoetherianRing I))
  refine ⟨W, hCW, ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.Subset.refl _),
    (PrimeSpectrum.mem_basicOpen _ _).mpr hNZ⟩, ?_⟩
  intro y hy L _ _ z hz
  subst y
  obtain ⟨w, hw⟩ := actualFieldPoint_lift_to_quotient x z hy.1
  have hMem : w (IsLocalRing.closedPoint L) ∈ PrimeSpectrum.basicOpen d := by
    rw [← ha]
    change π (w (IsLocalRing.closedPoint L)) ∈ PrimeSpectrum.basicOpen a
    change (w ≫ π) (IsLocalRing.closedPoint L) ∈ _
    rw [hw]
    exact hy.2
  rw [← hw]
  exact (actualFibreFinite_cartesian_iff G π w).mp
    (actualFibreFinite_of_stable_localization H d hGood w hMem)

end WP.AlgebraicGeometry.MarkedCurves
