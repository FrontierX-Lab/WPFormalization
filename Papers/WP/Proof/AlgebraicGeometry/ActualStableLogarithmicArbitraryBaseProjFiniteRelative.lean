import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBasePositiveCoverDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePrimeFibreRelativeLineLift
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Actual finite relative projections produce the original logarithmic
positive cover from geometric positivity and exactness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.AffineH1

/-- Positive exactness of an actual finite affine cover forces vanishing
of the first native cohomology of the same quasicoherent module. -/
theorem actualGroundAffineOrderedCechNativeH1_zero_of_positiveExact
    {D : Type} [CommRing D] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of D))
    (M : X.Modules) [M.IsQuasicoherent] {a : ℕ}
    (U : Fin a → X.Opens) (hU : iSup U = ⊤) (hAff : ∀ j, IsAffineOpen (U j))
    (hExact : actualOrderedCechPositiveExact
      (actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj M) U)) :
    Subsingleton (actualNativeAffineModuleCohomology q M 1) := by
  let F := (affineGroundModuleSheafFunctor q).obj M
  let C := actualFiniteOrderedCechComplex F U
  have h : C.ExactAt 1 := by
    apply (C.exactAt_iff' 0 1 2 (by simp) (by simp)).mpr
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    exact hExact 0
  let e := actualFiniteOrderedCechHomologyOneEquivOpenCover F U ≪≫ₗ
    actualAffineModuleCechH1LinearEquivNative q M U hAff hU
  have hz : IsZero (C.homology 1) := h.isZero_homology
  obtain ⟨hS⟩ := ModuleCat.isZero_iff_subsingleton.mp hz
  exact ⟨fun x y => e.symm.injective (hS _ _)⟩

end WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R B : Type} [CommRing R] [Field B] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev Z := Spec (CommRingCat.of R)
private abbrev D (z : Z (R := R)) := Localization.AtPrime z.asIdeal
private abbrev baseLocal (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (D z)))
private abbrev P (z : Z (R := R)) (i) := (q F).fiberι z ⁻¹ᵁ O F A i
private abbrev v (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition (O F A) (u F A) ((q F).fiberι z)
private abbrev S (z : Z (R := R)) (d : ℕ) := actualZariskiLinePowerSections (P F A z) (v F A z) d
private abbrev V (z : Z (R := R)) {d : ℕ} (s : S F A z d) :=
  actualZariskiLinePowerSections_nonvanishing (P F A z) (v F A z) s

set_option maxHeartbeats 1500000 in
-- The relative map and every logarithmic power use the original base and scheme fibres.
/-- Finite maps on the genuine prime-localized schemes and genuine eventual
geometric positive exactness give the original affine positive logarithmic
cover from any original residue affine positive subcover. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_primeFiniteRelativeLines
    (m : Z (R := R) → ℕ) (ρ : ∀ z : Z (R := R), Polynomial B →+* D z)
    (hMap : ∀ z : Z (R := R), ∃ f : pullback (q F) (baseLocal z) ⟶ Line B (D z) (ρ z),
      IsFinite f ∧ f ≫ toBase B (D z) (ρ z) = pullback.snd (q F) (baseLocal z))
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech (q F) (O F A) A.frame A.covers z d))
    (hFibre : ∀ z (x : (q F).fiber z), ∃ (d : ℕ) (_ : 0 < d) (s : S F A z d),
      IsAffineOpen (V F A z s) ∧ x ∈ V F A z s) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  let : IsProper (q F) := F.prestable.proper
  let : Flat (q F) := F.prestable.flat
  have hAff (i : Fin A.size) : IsAffineOpen (O F A i) := (A.opens i).property
  have hRes (z : Z (R := R)) (d : ℕ) (hm : m z ≤ d) :=
    actualRankOnePrimeResidueOrderedCech_positiveExact_of_algebraicClosure
      (q F) (O F A) A.frame A.covers hAff z d (hEx z d hm)
  have ha (z : Z (R := R)) (i : Fin A.size) : IsAffineOpen (P F A z i) := by
    let : IsAffineHom ((q F).fiberι z) := MorphismProperty.of_isPullback
      (P := @IsAffineHom)
      (IsPullback.of_hasPullback (q F) ((Z (R := R)).fromSpecResidueField z)).flip inferInstance
    exact (hAff i).preimage ((q F).fiberι z)
  have haTop (z : Z (R := R)) (i : Fin A.size) : IsAffineOpen (⊤ ⊓ P F A z i) := by
    rw [top_inf_eq]
    exact ha z i
  let p (z : Z (R := R)) := (q F).fiberToSpecResidueField z
  let (z : Z (R := R)) : IsProper (p z) := by
    change IsProper (pullback.snd (q F) ((Z (R := R)).fromSpecResidueField z))
    infer_instance
  have hab (z : Z (R := R)) (i j : Fin A.size) : IsAffineOpen (⊤ ⊓ (P F A z i ⊓ P F A z j)) := by
    let : ((q F).fiber z).IsSeparated := ⟨by rw [← terminal.comp_from (p z)]; infer_instance⟩
    rw [top_inf_eq]
    exact (ha z i).inf (ha z j)
  have hUnit (z : Z (R := R)) (i j) : IsUnit (v F A z i j) :=
    (actualOpenFrameTransition (O F A) A.frame i j).isUnit.map
      (((q F).fiberι z).app (O F A i ⊓ O F A j)).hom
  apply actualRankOneSectionProj_affinePositiveCover_of_primeFiniteRelativeLines
    (q F) (O F A) A.frame A.covers m ρ hMap
  · intro z d hm
    let k := actualAffineFibreToPrimeLocalization (q F) z
    let j := pullback.fst (q F) (baseLocal z)
    let N := (Scheme.Modules.pullback j).obj (actualStableCanonicalLogarithmicLine_arbitraryBase F)
    let E := actualRankOneFrame_pullback (O F A) A.frame j (Iso.refl N) A.covers
    let W (i : Fin A.size) := j ⁻¹ᵁ O F A i
    let U (i : Fin A.size) := k ⁻¹ᵁ W i
    let L := actualZariskiGluedLine U (fun i j =>
      actualZariskiGluedLine_restrictTransition W
        (fun i j => (actualOpenFrameTransition W E i j).val) k i j ^ d)
    let Q := p z ≫ Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) z).inv
    have hj := j.iSup_preimage_eq_top A.covers
    have hU := k.iSup_preimage_eq_top hj
    have hEq (i : Fin A.size) : U i = P F A z i := by
      change k ⁻¹ᵁ j ⁻¹ᵁ O F A i = _
      rw [← Scheme.Hom.comp_preimage, actualAffineFibreToPrimeLocalization_fst]
    have hA' (i : Fin A.size) : IsAffineOpen (U i) := (hEq i).symm ▸ ha z i
    let T := actualRankOneFrame_pullback W E k (Iso.refl _) hj
    have hCoeff : (fun i j => (actualOpenFrameTransition U T i j).val) =
        actualZariskiGluedLine_restrictTransition W
          (fun i j => (actualOpenFrameTransition W E i j).val) k :=
      actualRankOneFrame_pullback_transition W E k (Iso.refl _) hj
    let : L.IsLocallyFree := by
      dsimp only [L]
      rw [← hCoeff]
      exact actualZariskiLinePower_locallyFree U T hU d
    let : L.IsQuasicoherent := inferInstance
    change Subsingleton (actualNativeAffineModuleCohomology Q L 1)
    exact actualGroundAffineOrderedCechNativeH1_zero_of_positiveExact Q L U hU hA'
      (hRes z d hm)
  · intro z x
    obtain ⟨d, hd, hm, s, hs, -⟩ :=
      actualZariskiLinePowerSections_basis_of_affinePositiveSubcover (P F A z) (v F A z)
        (haTop z) (hab z) (hUnit z) (p z) (hFibre z) (m z)
        (show x ∈ (⊤ : ((q F).fiber z).Opens) from trivial)
    exact ⟨d, hd, hm, s, hs⟩
  · intro z x y hxy
    exact actualZariskiLinePowerSections_separates_of_affinePositiveSubcover (P F A z) (v F A z)
      (haTop z) (hab z) (hUnit z) (p z) (hFibre z) (m z) hxy

private abbrev k (z : Z (R := R)) := ↥((Z (R := R)).residueField z)
private abbrev residueMap (z : Z (R := R)) := (Z (R := R)).fromSpecResidueField z
private abbrev geomMap (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (k z) (AlgebraicClosure (k z))))
private abbrev geometricFamily (z : Z (R := R)) :=
  cartesianStableFamily (cartesianStableFamily F (residueMap z)) (geomMap z)

/-- The actual affine positive logarithmic cover follows from finite relative
maps on the original prime localizations and genuine geometric positivity and
eventual exactness. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_primeFiniteRelativeLinesAndGeometric
    (m : Z (R := R) → ℕ) (ρ : ∀ z : Z (R := R), Polynomial B →+* D z)
    (hMap : ∀ z : Z (R := R), ∃ f : pullback (q F) (baseLocal z) ⟶ Line B (D z) (ρ z),
      IsFinite f ∧ f ≫ toBase B (D z) (ρ z) = pullback.snd (q F) (baseLocal z))
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech (q F) (O F A) A.frame A.covers z d))
    (hGeo : ∀ z : Z (R := R),
      actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase (geometricFamily F z)
        (actualStableLogarithmicFiniteFrames_arbitraryBase (geometricFamily F z))) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  apply actualStableLogarithmicProj_affinePositiveCover_of_primeFiniteRelativeLines
    F A m ρ hMap hEx
  intro z
  exact actualStableLogarithmicProj_residueAffinePositiveCover_of_geometric_arbitraryBase F A z
    (actualStableLogarithmicFiniteFrames_arbitraryBase (geometricFamily F z)) (hGeo z)

end WP.AlgebraicGeometry.MarkedCurves
