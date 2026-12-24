import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFibreComplementarySection
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionProjectiveMorphismFromResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionPositiveDivisorSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueOrderedCechPositiveExact

/-! The original trinion's normalized residue section makes the genuine
three-marked morphism depend only on actual base change of sections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev B := cartesianStableFamily (A F) (r (R := R))
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev p := (B F).prestable.projection
private abbrev f := pullback.fst (q F) (r (R := R))
private abbrev H := IsPullback.of_hasPullback (q F) (r (R := R))
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev N := actualSingleMarkDivisorLine (B F) 2
private abbrev e := actualSingleMarkDivisorLine_baseChangeIso (A F) (r (R := R)) 2
private abbrev τ := actualGroundPullbackSection (q F) (p F) (f F) (H F).w
  (M F) (N F) (e F).hom ⊤

set_option maxHeartbeats 1200000 in
-- The normalized seed is produced on the actual Cartesian residue curve.
/-- Surjectivity of the genuine closed-fibre section map of the third
Cartier line produces a morphism preserving all original trinion marks. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_closedFibreSurj
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (hSurj : Function.Surjective (τ F)) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, (A F).prestable.marks i ≫ a = originalRelativeMark K (basePoint K R ρ) i := by
  obtain ⟨u,_,_,hg,h₀,h₁⟩ :=
    exists_actualTrinionFibre_normalizedComplementarySection F (k (R := R)) (r (R := R))
  exact @exists_actualTrinion_markedRelativeLineMorphism_of_residueSection
    R _ _ (A F) K _ ρ u hg h₀ h₁ hSurj

variable {m : ℕ} (U : Fin m → (X F).Opens)
private abbrev V (i : Fin m) := f F ⁻¹ᵁ U i
private abbrev C :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (q F)).obj (M F)) U
private abbrev D :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor (p F)).obj (N F)) (V F U)
private abbrev Q (a : ℕ) :=
  (LinearMap.ker ((C F U).d (a + 1) (a + 2)).hom) ⧸
    LinearMap.range (actualCechDifferentialToCycles (C F U) a)

set_option maxHeartbeats 1200000 in
-- The literal finite ordered complexes use the same affine framed cover and fibre.
/-- The genuine canonical trinion morphism follows from finite positive
Čech cohomology and residue exactness in degrees two and above. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_affineCech_higherExact
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (hU : iSup U = ⊤) (hAff : ∀ t, IsAffineOpen (U t))
    (hFrames : ∀ t, Nonempty ((M F).restrict (U t).ι ≅
      SheafOfModules.unit (U t).toScheme.ringCatSheaf))
    (hFinite : ∀ a, Module.Finite R (Q F U a))
    (hHigher : ∀ j : ℕ, Function.Exact (fun x : (D F U).X (j + 1) =>
      ((D F U).d (j + 1) (j + 2)).hom x)
        (fun x : (D F U).X (j + 2) => ((D F U).d (j + 2) (j + 3)).hom x)) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, (A F).prestable.marks i ≫ a = originalRelativeMark K (basePoint K R ρ) i :=
  exists_actualTrinion_markedRelativeLineMorphism_of_closedFibreSurj F K ρ
    (actualTrinionPositiveDivisorSection_surjective_of_affineCech_higherExact F U
      hU hAff hFrames hFinite hHigher)

set_option maxHeartbeats 1250000 in
-- All residue degrees use the original Cartier line on the actual Cartesian fibre.
/-- Finite positive Čech cohomology over the original ring is sufficient:
all the residue exactness needed for the genuine marked trinion map
comes from the original normalized projective-line fibre. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_finitePositiveCech
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (hU : iSup U = ⊤) (hAff : ∀ t, IsAffineOpen (U t))
    (hFrames : ∀ t, Nonempty ((M F).restrict (U t).ι ≅
      SheafOfModules.unit (U t).toScheme.ringCatSheaf))
    (hFinite : ∀ a, Module.Finite R (Q F U a)) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, (A F).prestable.marks i ≫ a = originalRelativeMark K (basePoint K R ρ) i := by
  refine exists_actualTrinion_markedRelativeLineMorphism_of_affineCech_higherExact F U K ρ
    hU hAff hFrames hFinite ?_
  intro j
  exact actualGenusZeroTrinionFibre_orderedCech_positiveExact F
    (k (R := R)) (r (R := R)) (V F U) (j + 1)

end WP.AlgebraicGeometry.MarkedCurves
