import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointScalarResidueShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedFlatSmoothProperCoefficientModels
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoConstructibleStratum
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCoefficientConstructibleCover
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveFinitePresentation

/-! The original stable one-pointed genus-one family has a finite coefficient model
whose every actual field fibre is a punctured marked short cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage WeierstrassProjective

variable {A : Type} [CommRing A] {X : Scheme.{0}}

private abbrev specRing (A : Type) [CommRing A] := Spec (CommRingCat.of A)

private abbrev shortMarks (a b : A) : Fin 1 → (specRing A ⟶ projectiveCurve A a b) :=
  fun _ => mark A a b

private abbrev shortMarks_over (a b : A) (j : Fin 1) : shortMarks a b j ≫ toBase A a b = 𝟙 _ :=
  mark_section A a b

/-- A locus consisting of actual punctured marked short curves in all field-valued lifts. -/
def actualShortMarkedFieldFibreLocus (p : X ⟶ specRing A) (m : Fin 1 → (specRing A ⟶ X))
    (hm : ∀ i, m i ≫ p = 𝟙 _) : Set (PrimeSpectrum A) :=
  {x | ∃ a b : A, (a ∉ x.asIdeal ∨ b ∉ x.asIdeal) ∧
    x ∈ actualMarkedIsoFieldFibreLocus p (toBase A a b) m hm (shortMarks a b) (shortMarks_over a b)}

private theorem exists_constructible_actualShortMarkedFieldFibreLocus_cover
    [Algebra ℚ A] [IsNoetherianRing A] {T : Scheme.{0}}
    (F : StableMarkedCurveFamily T 1 1) (q : T ⟶ specRing A) (p : X ⟶ specRing A)
    [IsProper p] [LocallyOfFinitePresentation p] [Flat p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback q p) (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Fin 1 → (specRing A ⟶ X)) (hm : ∀ j, m j ≫ p = 𝟙 _)
    (hRead : ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = q ≫ m j)
    (hD : Pairwise fun j k => Disjoint (Set.range (m j)) (Set.range (m k)))
    (hSm : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j))) (x : PrimeSpectrum A)
    (hx : x ∈ Set.range q) :
    ∃ W : Set (PrimeSpectrum A),
      IsConstructible W ∧ x ∈ W ∧ W ⊆ actualShortMarkedFieldFibreLocus p m hm := by
  obtain ⟨a, b, hN, ⟨e⟩⟩ :=
    exists_actualStableOnePointScalarModel_atImageShort F q p hp E hE m hm hRead hD hSm x hx
  let r := toBase A a b
  let : IsProper r := toBase_isProper A a b
  let : LocallyOfFinitePresentation r := toBase_locallyOfFinitePresentation A a b
  obtain ⟨W, hW, hxW, hGood⟩ := exists_actualMarkedIso_constructibleStratum p r m hm
    (shortMarks a b) (shortMarks_over a b) x e
  let U : Set (PrimeSpectrum A) := (PrimeSpectrum.basicOpen a : Set _) ∪ PrimeSpectrum.basicOpen b
  have hU : IsConstructible U :=
    PrimeSpectrum.isConstructible_basicOpen.union PrimeSpectrum.isConstructible_basicOpen
  refine ⟨W ∩ U, hW.inter hU, ⟨hxW, hN⟩, fun y hy => ⟨a, b, hy.2, hGood hy.1⟩⟩

private theorem actualCoefficient_nonzero_at_fieldPoint {K : Type} [Field K]
    (f : CommRingCat.of A ⟶ CommRingCat.of K) (a : A)
    (ha : a ∉ ((Spec.map f) (IsLocalRing.closedPoint K)).asIdeal) : f a ≠ 0 := by
  intro h
  apply ha
  change f a ∈ IsLocalRing.maximalIdeal K
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  exact h

private def actualFieldShortBaseIso {K : Type} [Field K]
    (f : CommRingCat.of A ⟶ CommRingCat.of K) (a b : A) :
    MarkedFamilyIso (toBase K (f a) (f b)) (pullback.snd (toBase A a b) (Spec.map f))
      (shortMarks (f a) (f b))
      (cartesianMarks (toBase A a b) (Spec.map f) (shortMarks a b) (shortMarks_over a b)) := by
  let : Algebra A K := f.hom.toAlgebra
  exact ⟨projectiveCurveBaseChange A K a b, projectiveCurveBaseChange_toBase A K a b,
    fun _ => projectiveCurveBaseChange_mark A K a b⟩

/-- The refined coefficient base has field fibres isomorphic to actual punctured short cubics. -/
theorem actualShortMarkedFieldFibreLocus_markedIso {K : Type} [Field K]
    (p : X ⟶ specRing A) (m : Fin 1 → (specRing A ⟶ X)) (hm : ∀ j, m j ≫ p = 𝟙 _)
    (z : specRing K ⟶ specRing A)
    (hz : z (IsLocalRing.closedPoint K) ∈ actualShortMarkedFieldFibreLocus p m hm) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ Nonempty (MarkedFamilyIso (pullback.snd p z) (toBase K a b)
      (cartesianMarks p z m hm) (shortMarks a b)) := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective z
  obtain ⟨a, b, hN, e⟩ := hz
  obtain ⟨E⟩ := e K (Spec.map f) rfl
  exact ⟨f a, f b,
    hN.imp (actualCoefficient_nonzero_at_fieldPoint f a)
      (actualCoefficient_nonzero_at_fieldPoint f b),
    ⟨E.trans (actualFieldShortBaseIso f a b).symm⟩⟩

set_option maxHeartbeats 2100000 in
-- Constructible loci and their actual finite-coefficient refinements are pulled back.
/-- Every original stable one-pointed genus-one family over a complex algebra is the
literal Cartesian extension of a finite coefficient model with marked field fibres
all isomorphic to true punctured short Weierstrass curves. -/
theorem exists_actualStableOnePointAllFibreFiniteCoefficientModel
    (R : Type) [CommRing R] [Algebra ℂ R] (F : StableMarkedCurveFamily (specRing R) 1 1) :
    ∃ (v : Finset R) (Z : Scheme.{0}) (p : Z ⟶ stageSpec ℂ R v)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R v) p)
      (m : Fin 1 → (stageSpec ℂ R v ⟶ Z)) (hm : ∀ j, m j ≫ p = 𝟙 _),
      IsProper p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
      HasActualNodalFieldFibres p ∧ GeometricallyReduced p ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R v ≫ m j) ∧
      (∀ j, Nonempty (SmoothSectionNeighbourhood p (m j))) ∧
      ∀ (K : Type) [Field K] (z : specRing K ⟶ stageSpec ℂ R v),
        ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧
          Nonempty (MarkedFamilyIso (pullback.snd p z) (toBase K a b)
            (cartesianMarks p z m hm) (shortMarks a b)) := by
  obtain ⟨w, Y, p, E, m, hFlat, hFP, hProper, hNodal, _, hE, hm, hRead, hD, hSm⟩ :=
    exists_actualStableMarkedCurveFlatNodalSmoothMarksProperFiniteCoefficientModel R F
  let : Flat p := hFlat
  let : LocallyOfFinitePresentation p := hFP
  let : IsProper p := hProper
  let A := affineFiniteCoefficientAlgebra ℂ R w
  let q := baseMap ℂ R w
  let : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R w
  let : Algebra ℚ A := ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨W, hW, hImage, hGood⟩ := exists_constructibleImageCover (algebraMap A R)
    (actualShortMarkedFieldFibreLocus p m hm) (fun x =>
      exists_constructible_actualShortMarkedFieldFibreLocus_cover (A := A) F q p hNodal
        E hE m hm hRead hD hSm _ ⟨x, rfl⟩)
  obtain ⟨v, h, hV⟩ := exists_actualFiniteCoefficientStage_constructibleCover ℂ R w W hW hImage
  let B := affineFiniteCoefficientAlgebra ℂ R v
  let φ : A →+* B := (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom
  let u := Spec.map (CommRingCat.ofHom φ)
  let p' := pullback.fst u p
  let m' (j : Fin 1) := actualScalarSection u p (m j) (hm j)
  let hm' (j : Fin 1) := actualScalarSection_fst u p (m j) (hm j)
  have hU : baseMap ℂ R v ≫ u = q := (affineFiniteCoefficientSchemeCone ℂ R).w ((homOfLE h).op)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement (baseMap ℂ R v) u q hU p
    F.prestable.projection E hE F.prestable.marks F.prestable.section_eq m hm hRead
  have hN' : HasActualNodalFieldFibres p' := actualNodalFieldFibres_pullback_fst p u hNodal
  refine ⟨v, _, p', E', m', hm', inferInstance, inferInstance, inferInstance,
    hN', geometricallyReduced_of_actualNodalFieldFibres p' hN', hE', hRead', ?_, ?_⟩
  · intro j
    exact ⟨actualScalarSection_smoothNeighbourhood u p (m j) (hm j) (hSm j).some⟩
  · intro K _ z
    have hx : (z ≫ u) (IsLocalRing.closedPoint K) ∈ actualShortMarkedFieldFibreLocus p m hm := by
      change PrimeSpectrum.comap φ (z (IsLocalRing.closedPoint K)) ∈
        actualShortMarkedFieldFibreLocus p m hm
      exact hGood _ (hV (z (IsLocalRing.closedPoint K)))
    obtain ⟨a, b, hPunctured, ⟨C⟩⟩ := actualShortMarkedFieldFibreLocus_markedIso p m hm (z ≫ u) hx
    let Cmp := actualMarkedIso_from_scalarComparison u p p' (Iso.refl _) (Category.id_comp _)
      m' hm' m hm (fun j => by
        rw [show (Iso.refl (pullback u p)).hom = 𝟙 _ from rfl, Category.id_comp]
        exact actualScalarSection_snd u p (m j) (hm j))
    let J := (Cmp.cartesian z hm' (cartesianMarks_snd p u m hm)).trans
      (iteratedCartesianMarkedIso p u z m hm)
    exact ⟨a, b, hPunctured, ⟨J.trans C⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
