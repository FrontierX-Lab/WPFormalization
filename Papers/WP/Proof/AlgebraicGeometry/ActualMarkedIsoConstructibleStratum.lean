import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoFractionLocalization
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

/-! A marked isomorphism on the actual residue fibre spreads to a
constructible neighbourhood on the closure of that prime. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A : Type} [CommRing A] {X Y : Scheme.{0}} {n : ℕ}

private abbrev SpecRing (A : Type) [CommRing A] := Spec (CommRingCat.of A)

/-- The subset where every actual field-valued lift carries an ordered
marked isomorphism. -/
def actualMarkedIsoFieldFibreLocus (p : X ⟶ SpecRing A) (r : Y ⟶ SpecRing A)
    (a : Fin n → (SpecRing A ⟶ X)) (ha : ∀ i, a i ≫ p = 𝟙 _)
    (b : Fin n → (SpecRing A ⟶ Y)) (hb : ∀ i, b i ≫ r = 𝟙 _) : Set (PrimeSpectrum A) :=
  {x | ∀ (K : Type) [Field K] (z : SpecRing K ⟶ SpecRing A),
    z (IsLocalRing.closedPoint K) = x →
    Nonempty (MarkedFamilyIso (pullback.snd p z) (pullback.snd r z)
      (cartesianMarks p z a ha) (cartesianMarks r z b hb))}

private theorem actualFieldPoint_factors_through_locallyClosed {K : Type} [Field K]
    (x : PrimeSpectrum A) (f : A) (d : A ⧸ x.asIdeal)
    (hf : Ideal.Quotient.mk x.asIdeal f = d) (z : SpecRing K ⟶ SpecRing A)
    (h : z (IsLocalRing.closedPoint K) ∈
      PrimeSpectrum.zeroLocus (x.asIdeal : Set A) ∩ (PrimeSpectrum.basicOpen f : Set _)) :
    ∃ u : SpecRing K ⟶ SpecRing (Localization.Away d),
      u ≫ Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ x.asIdeal) (Localization.Away d))) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) = z := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  have hIdeal : (IsLocalRing.closedPoint K).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  have hKer : ∀ x' ∈ x.asIdeal, φ.hom x' = 0 := by
    intro x' hx'
    have H := (PrimeSpectrum.mem_zeroLocus _ _).mp h.1 hx'
    change φ.hom x' ∈ (IsLocalRing.closedPoint K).asIdeal at H
    rw [hIdeal] at H
    exact H
  have hNZ : φ.hom f ≠ 0 := by
    intro H
    apply (PrimeSpectrum.mem_basicOpen _ _).mp h.2
    change φ.hom f ∈ (IsLocalRing.closedPoint K).asIdeal
    rw [H]
    exact Ideal.zero_mem _
  let g := Ideal.Quotient.lift x.asIdeal φ.hom hKer
  have hg : IsUnit (g d) := by
    rw [← hf, Ideal.Quotient.lift_mk]
    exact isUnit_iff_ne_zero.mpr hNZ
  let l : Localization.Away d →+* K := IsLocalization.Away.lift d hg
  refine ⟨Spec.map (CommRingCat.ofHom l), ?_⟩
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change l (algebraMap (A ⧸ x.asIdeal) (Localization.Away d) (Ideal.Quotient.mk x.asIdeal a)) = _
  rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]

/-- The ideal residue field point is the original scheme residue field
point after the canonical affine residue comparison. -/
private theorem actualIdealResidueFieldPoint_comp (x : PrimeSpectrum A) :
    Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).hom ≫
      (SpecRing A).fromSpecResidueField x =
    Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ x.asIdeal) x.asIdeal.ResidueField)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) := by
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id]
  simp only [← Spec.map_comp]
  rfl

/-- At any point with a marked residue comparison, a genuine constructible
subset containing that point has the same comparison on every field fibre. -/
theorem exists_actualMarkedIso_constructibleStratum [IsNoetherianRing A]
    (p : X ⟶ SpecRing A) (r : Y ⟶ SpecRing A)
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact r] [QuasiSeparated r] [LocallyOfFinitePresentation r]
    (a : Fin n → (SpecRing A ⟶ X)) (ha : ∀ i, a i ≫ p = 𝟙 _)
    (b : Fin n → (SpecRing A ⟶ Y)) (hb : ∀ i, b i ≫ r = 𝟙 _)
    (x : PrimeSpectrum A)
    (e : MarkedFamilyIso (pullback.snd p ((SpecRing A).fromSpecResidueField x))
      (pullback.snd r ((SpecRing A).fromSpecResidueField x))
      (cartesianMarks p ((SpecRing A).fromSpecResidueField x) a ha)
      (cartesianMarks r ((SpecRing A).fromSpecResidueField x) b hb)) :
    ∃ W : Set (PrimeSpectrum A), IsConstructible W ∧ x ∈ W ∧
      W ⊆ actualMarkedIsoFieldFibreLocus p r a ha b hb := by
  let I := x.asIdeal
  have _ : I.IsPrime := x.isPrime
  let B := A ⧸ I
  let L := I.ResidueField
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let v := Spec.map (CommRingCat.ofHom (algebraMap B L))
  let w := Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).hom
  let z := (SpecRing A).fromSpecResidueField x
  let p' := pullback.snd p π
  let r' := pullback.snd r π
  let a' := cartesianMarks p π a ha
  let b' := cartesianMarks r π b hb
  let ha' := cartesianMarks_snd p π a ha
  let hb' := cartesianMarks_snd r π b hb
  have hZ : w ≫ z = v ≫ π := actualIdealResidueFieldPoint_comp x
  have e' : MarkedFamilyIso (pullback.snd p (v ≫ π)) (pullback.snd r (v ≫ π))
      (cartesianMarks p (v ≫ π) a ha) (cartesianMarks r (v ≫ π) b hb) :=
    hZ ▸ actualMarkedIso_over_composite z w p r a ha b hb e
  let E := (iteratedCartesianMarkedIso p π v a ha).trans
    (e'.trans (iteratedCartesianMarkedIso r π v b hb).symm)
  obtain ⟨i, ⟨F⟩⟩ := exists_actualMarkedIso_over_fractionLocalization B L p' r' a' ha' b' hb' E
  let d := fractionLocalizationDenominator B i.unop
  let s := (actualFractionLocalizationSchemeBase B).app i
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective d
  have hNF : f ∉ I := fun hfI ↦ fractionLocalizationDenominator_ne_zero B i.unop
    (hf.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hfI))
  let W := PrimeSpectrum.zeroLocus (I : Set A) ∩ (PrimeSpectrum.basicOpen f : Set _)
  have hCW : IsConstructible W := by
    apply IsConstructible.inter _ (PrimeSpectrum.isConstructible_basicOpen (f := f))
    rw [← isConstructible_compl]
    exact IsRetrocompact.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
      (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (Ideal.fg_of_isNoetherianRing I))
  refine ⟨W, hCW, ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.Subset.refl _),
    (PrimeSpectrum.mem_basicOpen _ _).mpr hNF⟩, ?_⟩
  intro y hy K _ g hg
  obtain ⟨u, hu⟩ := actualFieldPoint_factors_through_locallyClosed x f d hf g (hg ▸ hy)
  have hU : u ≫ (s ≫ π) = g := hu
  have e'' := (iteratedCartesianMarkedIso p π s a ha).symm.trans
    (F.trans (iteratedCartesianMarkedIso r π s b hb))
  exact ⟨hU ▸ actualMarkedIso_over_composite (s ≫ π) u p r a ha b hb e''⟩

end WP.AlgebraicGeometry.MarkedCurves
