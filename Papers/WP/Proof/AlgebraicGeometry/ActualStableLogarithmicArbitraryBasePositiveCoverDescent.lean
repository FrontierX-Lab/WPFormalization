import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBaseProjFromFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePositiveAffineCoverFlatDescent

/-! Affine positive logarithmic covers descend along actual flat base changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev Z := Spec (CommRingCat.of R)

private abbrev coeff {X : Scheme.{0}} {M : X.Modules} {ι : Type} (U : ι → X.Opens)
    (G : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (i j : ι) : Γ(X, U i ⊓ U j) := actualOpenFrameTransition U G i j

section Affine

variable {K : Type} [CommRing K]
  (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev E := cartesianStableFamily F b
private abbrev f := pullback.fst (q F) b
private abbrev U (i : Fin A.size) := f F b ⁻¹ᵁ O F A i
private abbrev w :=
  actualZariskiGluedLine_restrictTransition (O F A) (coeff (O F A) A.frame) (f F b)

/-- An actual affine positive cover of the changed family in its own
arbitrary frames is also a cover in the literal inverse-image frames. -/
theorem actualStableLogarithmicProj_inheritedAffinePositiveCover_arbitraryBase
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase (E F b))
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase (E F b) B) :
    ∀ y : ↥(pullback (q F) b : Scheme.{0}),
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections (U F A b) (w F A b) d),
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (U F A b) (w F A b) s) ∧
          y ∈ actualZariskiLinePowerSections_nonvanishing (U F A b) (w F A b) s := by
  intro y
  obtain ⟨d, hd, s, hs, hy⟩ := h y
  let e := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b
  let G := actualRankOneFrame_pullback (O F A) A.frame (f F b) e A.covers
  have hU : iSup (U F A b) = ⊤ := (f F b).iSup_preimage_eq_top A.covers
  let P (i : Fin B.size) := (B.opens i).val
  let t := actualRankOnePowerSections_isoOfSheafIso P B.frame (U F A b) G
    (Iso.refl _) B.covers hU d s
  have hOpen : actualZariskiLinePowerSections_nonvanishing (U F A b) (coeff (U F A b) G) t =
      actualZariskiLinePowerSections_nonvanishing P (coeff P B.frame) s :=
    actualRankOnePowerSections_isoOfSheafIso_nonvanishing P B.frame (U F A b) G
      (Iso.refl _) B.covers hU s
  have hCoeff : coeff (U F A b) G = w F A b :=
    actualRankOneFrame_pullback_transition (O F A) A.frame (f F b) e A.covers
  obtain ⟨a, ha⟩ := actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq
    (U F A b) hCoeff t
  refine ⟨d, hd, a, ?_⟩
  rw [show actualZariskiLinePowerSections_nonvanishing (U F A b) (w F A b) a = _ from ha,
    hOpen]
  exact ⟨hs, hy⟩

end Affine

/-- Original affine positive logarithmic covers descend along an actual
surjective flat base change, with arbitrary original and changed affine frames. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_surjectiveFlatBaseChange_arbitraryBase
    {K : Type} [CommRing K] [Algebra R K] [Module.Flat R K]
    (hBase : Function.Surjective (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap R K)))) B) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let : IsProper (q F) := F.prestable.proper
  have hf : Function.Surjective (f F b) := by
    intro x
    obtain ⟨y, hy⟩ := hBase (q F x)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    exact ⟨z, hz⟩
  apply actualRankOneSectionProj_affinePositiveCover_of_surjectiveFlatBaseChange
    (IsPullback.of_hasPullback (q F) b) (O F A) A.frame A.covers
    (fun i => (A.opens i).property) hf
  exact actualStableLogarithmicProj_inheritedAffinePositiveCover_arbitraryBase F A b B h

section Geometric

private abbrev k (z : Z (R := R)) := ↥((Z (R := R)).residueField z)
private abbrev residueMap (z : Z (R := R)) := (Z (R := R)).fromSpecResidueField z
private abbrev geomMap (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (k z) (AlgebraicClosure (k z))))
private abbrev geometricFamily (z : Z (R := R)) :=
  cartesianStableFamily (cartesianStableFamily F (residueMap z)) (geomMap z)

/-- An affine positive logarithmic cover on an actual geometric fibre gives
a cover of the original residue fibre in the original inherited frames. -/
theorem actualStableLogarithmicProj_residueAffinePositiveCover_of_geometric_arbitraryBase
    (z : Z (R := R)) (B : ActualStableLogarithmicFiniteFramesArbitraryBase (geometricFamily F z))
    (h : actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase
      (geometricFamily F z) B) :
    ∀ y : (q F).fiber z,
      ∃ (d : ℕ) (_ : 0 < d)
        (s : actualZariskiLinePowerSections (U F A (residueMap z)) (w F A (residueMap z)) d),
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing
          (U F A (residueMap z)) (w F A (residueMap z)) s) ∧
          y ∈ actualZariskiLinePowerSections_nonvanishing
            (U F A (residueMap z)) (w F A (residueMap z)) s := by
  let E := cartesianStableFamily F (residueMap z)
  let A₀ := actualStableLogarithmicFiniteFrames_arbitraryBase E
  have hSpec : Function.Surjective (geomMap z) :=
    fun x => ⟨IsLocalRing.closedPoint (AlgebraicClosure (k z)), Subsingleton.elim _ x⟩
  have hR :=
    actualStableLogarithmicProj_affinePositiveCover_of_surjectiveFlatBaseChange_arbitraryBase
      (R := k z) (K := AlgebraicClosure (k z)) E A₀ hSpec B h
  exact actualStableLogarithmicProj_inheritedAffinePositiveCover_arbitraryBase F A
    (residueMap z) A₀ hR

private abbrev CechAtPrime (z : Z (R := R)) (d : ℕ) :=
  actualRankOnePrimeLocalOrderedCech (q F) (O F A) A.frame A.covers z d

/-- The original affine positive logarithmic cover follows from actual prime-local
perfect models and positivity and eventual exactness on the actual geometric fibres. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_perfectModelsAndGeometric_arbitraryBase
    (m : Z (R := R) → ℕ)
    (hModel : ∀ z d, m z ≤ d →
      ∃ (P : CochainComplex (ModuleCat.{0} (Localization.AtPrime z.asIdeal)) ℤ)
        (b : ℕ) (model : P ⟶ (CechAtPrime F A z d).extend ComplexShape.embeddingUpNat),
        QuasiIso model ∧ (∀ n : ℤ, (b : ℤ) ≤ n → Subsingleton (P.X n)) ∧
        (∀ n, Module.Finite (Localization.AtPrime z.asIdeal) (P.X n)) ∧
        (∀ n, Module.Projective (Localization.AtPrime z.asIdeal) (P.X n)))
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech (q F) (O F A) A.frame A.covers z d))
    (hGeo : ∀ z : Z (R := R),
      actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase (geometricFamily F z)
        (actualStableLogarithmicFiniteFrames_arbitraryBase (geometricFamily F z))) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  apply actualStableLogarithmicProj_affinePositiveCover_of_finiteProjectiveModels_arbitraryBase
    F A m hModel hEx
  intro z
  exact actualStableLogarithmicProj_residueAffinePositiveCover_of_geometric_arbitraryBase
    F A z (actualStableLogarithmicFiniteFrames_arbitraryBase (geometricFamily F z)) (hGeo z)

end Geometric

end WP.AlgebraicGeometry.MarkedCurves
