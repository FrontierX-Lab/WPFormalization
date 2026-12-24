import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionFixedDimensionModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionModelResidueFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoConstructibleStratum
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCoefficientConstructibleCover

/-! The original trinion admits a genuine Noetherian model whose every
field fibre is the same ordered marked projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable (R : Type) [CommRing R] [Algebra ℂ R]

private abbrev ground (A : Type) [CommRing A] [Algebra ℂ A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

private theorem actualStableTrinion_model_constructibleCover
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
    (w : Finset R) {Y : Scheme.{0}} (p : Y ⟶ stageSpec ℂ R w)
    [IsProper p] [LocallyOfFinitePresentation p]
    (E : F.prestable.curve ≅ pullback (baseMap ℂ R w) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (b : Fin 3 → (stageSpec ℂ R w ⟶ Y)) (hb : ∀ j, b j ≫ p = 𝟙 _)
    (hRead : ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R w ≫ b j) :
    let A := affineFiniteCoefficientAlgebra ℂ R w
    let z := ground A
    let r := pullback.snd (lineStructureMorphism ℂ) z
    ∃ v : Finset R, ∃ h : w ⊆ v, ∀ x : PrimeSpectrum (affineFiniteCoefficientAlgebra ℂ R v),
      PrimeSpectrum.comap (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom x ∈
        actualMarkedIsoFieldFibreLocus p r b hb (originalRelativeMark ℂ z)
          (originalRelativeMark_ground ℂ z) := by
  intro A z r
  let a := originalRelativeMark ℂ z
  let ha := originalRelativeMark_ground ℂ z
  let W := actualMarkedIsoFieldFibreLocus p r b hb a ha
  let q := baseMap ℂ R w
  let G := originalRelativeTrinionRationalStableFamily z
  have _ : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R w
  have _ : IsProper r := G.prestable.proper
  have _ : LocallyOfFinitePresentation r := G.prestable.lfp
  have hCover (x : PrimeSpectrum R) : ∃ U : Set (PrimeSpectrum A),
      Topology.IsConstructible U ∧ PrimeSpectrum.comap (algebraMap A R) x ∈ U ∧ U ⊆ W := by
    let u := q x
    let K := (stageSpec ℂ R w).residueField u
    let y := (stageSpec ℂ R w).fromSpecResidueField u
    obtain ⟨B⟩ := actualStableTrinionScalarModel_residueFibre_markedIso z (ground R) F
      q p E hE b hb hRead x
    let C := (actualGenusZeroTrinionFibre_markedIso_unique G K y).default
    exact exists_actualMarkedIso_constructibleStratum p r b hb a ha u (B.trans C.symm)
  obtain ⟨U, hU, hImage, hGood⟩ := exists_constructibleImageCover (algebraMap A R) W hCover
  obtain ⟨v, hw, hV⟩ := exists_actualFiniteCoefficientStage_constructibleCover ℂ R w U hU hImage
  exact ⟨v, hw, fun x ↦ hGood _ (hV x)⟩

private def actualScalarModel_fieldFibreIso_of_composite {A B : Type} [CommRing A] [CommRing B]
    {Y Z : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of A)) (r : Z ⟶ Spec (CommRingCat.of A))
    (s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
    (b : Fin 3 → (Spec (CommRingCat.of A) ⟶ Y)) (hb : ∀ j, b j ≫ p = 𝟙 _)
    (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of B))
    (c : Fin 3 → (Spec (CommRingCat.of L) ⟶ pullback r (z ≫ s)))
    (e : MarkedFamilyIso (pullback.snd p (z ≫ s)) (pullback.snd r (z ≫ s))
      (cartesianMarks p (z ≫ s) b hb) c) :
    MarkedFamilyIso (pullback.snd (pullback.fst s p) z) (pullback.snd r (z ≫ s))
      (cartesianMarks (pullback.fst s p) z (fun j ↦ actualScalarSection s p (b j) (hb j))
        (fun j ↦ actualScalarSection_fst s p (b j) (hb j))) c := by
  let a (j : Fin 3) := actualScalarSection s p (b j) (hb j)
  let ha (j : Fin 3) := actualScalarSection_fst s p (b j) (hb j)
  let F := actualMarkedIso_from_scalarComparison s p (pullback.fst s p) (Iso.refl _)
    (Category.id_comp _) a ha b hb (fun j ↦ by
      change a j ≫ 𝟙 (pullback s p) ≫ pullback.snd s p = s ≫ b j
      rw [Category.id_comp]
      exact actualScalarSection_snd s p (b j) (hb j))
  exact ((F.cartesian z ha (cartesianMarks_snd p s b hb)).trans
    (iteratedCartesianMarkedIso p s z b hb)).trans e

/-- The exact trinion finite coefficient model can be chosen to have
all of its actual geometric fibres the ordered original projective line. -/
theorem exists_actualStableTrinionAllFibreFiniteCoefficientModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) :
    ∃ (v : Finset R) (Z : Scheme.{0}) (p : Z ⟶ stageSpec ℂ R v)
      (E : F.prestable.curve ≅ pullback (baseMap ℂ R v) p)
      (b : Fin 3 → (stageSpec ℂ R v ⟶ Z)) (hb : ∀ j, b j ≫ p = 𝟙 _),
      SmoothOfRelativeDimension 1 p ∧ IsProper p ∧
      E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
      (∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = baseMap ℂ R v ≫ b j) ∧
      (Pairwise fun j l ↦ Disjoint (Set.range (b j)) (Set.range (b l))) ∧
      ∀ (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ stageSpec ℂ R v),
        Nonempty (MarkedFamilyIso (pullback.snd p z) (lineStructureMorphism L)
          (cartesianMarks p z b hb) (specialPoint L)) := by
  obtain ⟨w, Y, p, E, b, hSm, hP, hE, hb, hRead, hD⟩ :=
    exists_actualStableTrinionSmoothRelativeCurveFiniteCoefficientModel R F
  have _ : SmoothOfRelativeDimension 1 p := hSm
  have _ : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have _ : IsProper p := hP
  obtain ⟨v, hw, hV⟩ := actualStableTrinion_model_constructibleCover R F w p E hE b hb hRead
  let A := affineFiniteCoefficientAlgebra ℂ R w
  let B := affineFiniteCoefficientAlgebra ℂ R v
  let φ : A →+* B := (Subalgebra.inclusion (Algebra.adjoin_mono hw)).toRingHom
  let u := Spec.map (CommRingCat.ofHom φ)
  let p' := pullback.fst u p
  let b' (j : Fin 3) := actualScalarSection u p (b j) (hb j)
  let hb' (j : Fin 3) := actualScalarSection_fst u p (b j) (hb j)
  have hU : baseMap ℂ R v ≫ u = baseMap ℂ R w :=
    (affineFiniteCoefficientSchemeCone ℂ R).w ((homOfLE hw).op)
  obtain ⟨E', hE', hRead'⟩ := exists_actualMarkedModel_scalarRefinement
    (baseMap ℂ R v) u (baseMap ℂ R w) hU p F.prestable.projection E hE
    F.prestable.marks F.prestable.section_eq b hb hRead
  refine ⟨v, _, p', E', b', hb', MorphismProperty.pullback_fst _ _ hSm,
    inferInstance, hE', hRead', ?_, ?_⟩
  · intro j l hjl
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have H := congrArg (fun z ↦ pullback.snd u p z) hy
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at H
    change (b' l ≫ pullback.snd u p) y = (b' j ≫ pullback.snd u p) x at H
    rw [show b' l ≫ pullback.snd u p = u ≫ b l from actualScalarSection_snd u p (b l) (hb l),
      show b' j ≫ pullback.snd u p = u ≫ b j from actualScalarSection_snd u p (b j) (hb j),
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at H
    exact Set.disjoint_left.mp (hD hjl) ⟨u x, rfl⟩ ⟨u y, H⟩
  · intro L _ z
    let G := originalRelativeTrinionRationalStableFamily (ground A)
    have hx : (z ≫ u) (IsLocalRing.closedPoint L) =
        PrimeSpectrum.comap φ (z (IsLocalRing.closedPoint L)) := rfl
    obtain ⟨D⟩ := hV (z (IsLocalRing.closedPoint L)) L (z ≫ u) hx
    let C := (actualGenusZeroTrinionFibre_markedIso_unique G L (z ≫ u)).default
    let D' := actualScalarModel_fieldFibreIso_of_composite p G.prestable.projection u b hb L z _ D
    exact ⟨D'.trans C⟩

end WP.AlgebraicGeometry.MarkedCurves
