import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBasePositiveCoverDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFibreSectionLiftTransport

/-! Eventual fibre-section lifting implies the original logarithmic Proj
positive cover. The lift can be constructed after faithfully flat descent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

section RankOne

variable {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {a : ℕ}
  (q : X ⟶ Spec (CommRingCat.of R))
  (O : Fin a → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev RankSpec := Spec (CommRingCat.of R)
private abbrev PrimeRing (z : RankSpec (R := R)) := Localization.AtPrime z.asIdeal
private abbrev baseLocalization (z : RankSpec (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (PrimeRing z)))
private abbrev locFirst (z : RankSpec (R := R)) := pullback.fst q (baseLocalization z)
private abbrev locFibre (z : RankSpec (R := R)) := actualAffineFibreToPrimeLocalization q z
private abbrev locOpen (z : RankSpec (R := R)) (i : Fin a) := locFirst q z ⁻¹ᵁ O i
private abbrev locModule (z : RankSpec (R := R)) := (Scheme.Modules.pullback (locFirst q z)).obj M
private abbrev locFrame (hO : iSup O = ⊤) (z : RankSpec (R := R)) :=
  actualRankOneFrame_pullback O F (locFirst q z) (Iso.refl (locModule (M := M) q z)) hO
private abbrev baseCoeff (i j : Fin a) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev locCoeff (hO : iSup O = ⊤) (z : RankSpec (R := R)) (i j : Fin a) :
    Γ(pullback q (baseLocalization z), locOpen q O z i ⊓ locOpen q O z j) :=
  actualOpenFrameTransition (locOpen q O z) (locFrame q O F hO z) i j
private abbrev locOriginalCoeff (z : RankSpec (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (baseCoeff O F) (locFirst q z)
private abbrev fibreCoeff (z : RankSpec (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (baseCoeff O F) (q.fiberι z)
private abbrev fibreOpen (z : RankSpec (R := R)) (i : Fin a) := q.fiberι z ⁻¹ᵁ O i
private abbrev fibreSection (z : RankSpec (R := R)) (d : ℕ) :=
  actualZariskiLinePowerSections (fibreOpen q O z) (fibreCoeff q O F z) d
private abbrev fibreNonvanishing (z : RankSpec (R := R)) {d : ℕ} (s : fibreSection q O F z d) :=
  actualZariskiLinePowerSections_nonvanishing (fibreOpen q O z) (fibreCoeff q O F z) s

/-- Exact section lifts on the actual local curve give lifts of the
nonvanishing opens in the direct fibre frames. -/
theorem actualRankOnePowerSections_primeLocalFibreLift_of_sectionLift
    (hO : iSup O = ⊤) (z : RankSpec (R := R)) (d : ℕ)
    (hLift : Function.Surjective
      (actualZariskiLinePowerSections_pullback (locOpen q O z) (locCoeff q O F hO z)
        (locFibre q z) d))
    (s : fibreSection q O F z d) :
    ∃ t : actualZariskiLinePowerSections (locOpen q O z) (locOriginalCoeff q O F z) d,
      locFibre q z ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing
        (locOpen q O z) (locOriginalCoeff q O F z) t = fibreNonvanishing q O F z s := by
  let j := locFirst q z
  let g := locFibre q z
  let W := locOpen q O z
  let E := locFrame q O F hO z
  have hW : iSup W = ⊤ := j.iSup_preimage_eq_top hO
  have hComp : g ≫ j = q.fiberι z := actualAffineFibreToPrimeLocalization_fst q z
  obtain ⟨t, ht⟩ := actualRankOnePowerSections_nonvanishing_of_intermediateLift
    O F W E (Iso.refl (locModule (M := M) q z)) hComp hO hW hLift s
  have hFrame : locCoeff q O F hO z = locOriginalCoeff q O F z :=
    actualRankOneFrame_pullback_transition O F j (Iso.refl (locModule (M := M) q z)) hO
  obtain ⟨a₀, ha₀⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq W hFrame t
  exact ⟨a₀, by rw [ha₀]; exact ht⟩

/-- Eventual exact section lifting at every prime gives the affine
positive opens once the original fibre powers generate and separate. -/
theorem actualRankOneSectionProj_affinePositiveCover_of_primeSectionLifts [IsProper q]
    (hO : iSup O = ⊤) (m : RankSpec (R := R) → ℕ)
    (hLift : ∀ z d, m z ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback (locOpen q O z) (locCoeff q O F hO z)
        (locFibre q z) d))
    (hGen : ∀ z (x : q.fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : fibreSection q O F z d), x ∈ fibreNonvanishing q O F z s)
    (hSep : ∀ z (x y : q.fiber z), x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d) (s : fibreSection q O F z d),
        ¬ (x ∈ fibreNonvanishing q O F z s ↔ y ∈ fibreNonvanishing q O F z s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (baseCoeff O F) d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (baseCoeff O F) s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O (baseCoeff O F) s := by
  apply actualRankOneSectionProj_affinePositiveCover_of_primeLocalFibreSections
    q O F hO m
    (fun z d hd => actualRankOnePowerSections_primeLocalFibreLift_of_sectionLift
      q O F hO z d (hLift z d hd)) hGen hSep

end RankOne

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev Z := Spec (CommRingCat.of R)
private abbrev P (z : Z (R := R)) (i) := (q F).fiberι z ⁻¹ᵁ O F A i
private abbrev v (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition (O F A) (u F A) ((q F).fiberι z)
private abbrev S (z : Z (R := R)) (d : ℕ) := actualZariskiLinePowerSections (P F A z) (v F A z) d
private abbrev V (z : Z (R := R)) {d : ℕ} (s : S F A z d) :=
  actualZariskiLinePowerSections_nonvanishing (P F A z) (v F A z) s
private abbrev k (z : Z (R := R)) := ↥((Z (R := R)).residueField z)
private abbrev residueMap (z : Z (R := R)) := (Z (R := R)).fromSpecResidueField z
private abbrev geomMap (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (k z) (AlgebraicClosure (k z))))
private abbrev geometricFamily (z : Z (R := R)) :=
  cartesianStableFamily (cartesianStableFamily F (residueMap z)) (geomMap z)

private abbrev D (z : Z (R := R)) := Localization.AtPrime z.asIdeal
private abbrev baseLocal (z : Z (R := R)) := Spec.map (CommRingCat.ofHom (algebraMap R (D z)))
private abbrev first (z : Z (R := R)) := pullback.fst (q F) (baseLocal z)
private abbrev localOpen (z : Z (R := R)) (i : Fin A.size) := first F z ⁻¹ᵁ O F A i
private abbrev frame (z : Z (R := R)) :=
  actualRankOneFrame_pullback (O F A) A.frame (first F z) (Iso.refl _) A.covers
private abbrev coeff (z : Z (R := R)) (i j : Fin A.size) :
    Γ(pullback (q F) (baseLocal z), localOpen F A z i ⊓ localOpen F A z j) :=
  actualOpenFrameTransition (localOpen F A z) (frame F A z) i j

/-- At each prime, every sufficiently high actual residue section lifts.
The actual positive geometric fibre opens then yield an affine positive
cover for the original logarithmic section ring. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_primeSectionLifts
    (m : Z (R := R) → ℕ)
    (hLift : ∀ z d, m z ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback (localOpen F A z) (coeff F A z)
        (actualAffineFibreToPrimeLocalization (q F) z) d))
    (hFibre : ∀ z (x : (q F).fiber z), ∃ (d : ℕ) (_ : 0 < d) (s : S F A z d),
      IsAffineOpen (V F A z s) ∧ x ∈ V F A z s) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  let : IsProper (q F) := F.prestable.proper
  have hAff (i : Fin A.size) : IsAffineOpen (O F A i) := (A.opens i).property
  have ha (z : Z (R := R)) (i) : IsAffineOpen (P F A z i) := by
    let : IsAffineHom ((q F).fiberι z) := MorphismProperty.of_isPullback
      (P := @IsAffineHom)
      (IsPullback.of_hasPullback (q F) ((Z (R := R)).fromSpecResidueField z)).flip inferInstance
    exact (hAff i).preimage ((q F).fiberι z)
  have haTop (z : Z (R := R)) (i) : IsAffineOpen (⊤ ⊓ P F A z i) := by
    rw [top_inf_eq]
    exact ha z i
  let p (z : Z (R := R)) := (q F).fiberToSpecResidueField z
  let (z : Z (R := R)) : IsProper (p z) := by
    change IsProper (pullback.snd (q F) ((Z (R := R)).fromSpecResidueField z))
    infer_instance
  have hab (z : Z (R := R)) (i j) : IsAffineOpen (⊤ ⊓ (P F A z i ⊓ P F A z j)) := by
    let : ((q F).fiber z).IsSeparated := ⟨by rw [← terminal.comp_from (p z)]; infer_instance⟩
    rw [top_inf_eq]
    exact (ha z i).inf (ha z j)
  have hUnit (z : Z (R := R)) (i j) : IsUnit (v F A z i j) :=
    (actualOpenFrameTransition (O F A) A.frame i j).isUnit.map
      (((q F).fiberι z).app (O F A i ⊓ O F A j)).hom
  apply actualRankOneSectionProj_affinePositiveCover_of_primeSectionLifts (q F) (O F A)
    A.frame A.covers m hLift
  · intro z x
    obtain ⟨d, hd, hm, s, hs, -⟩ :=
      actualZariskiLinePowerSections_basis_of_affinePositiveSubcover (P F A z) (v F A z)
        (haTop z) (hab z) (hUnit z) (p z) (hFibre z) (m z)
        (show x ∈ (⊤ : ((q F).fiber z).Opens) from trivial)
    exact ⟨d, hd, hm, s, hs⟩
  · intro z x y hxy
    exact actualZariskiLinePowerSections_separates_of_affinePositiveSubcover (P F A z) (v F A z)
      (haTop z) (hab z) (hUnit z) (p z) (hFibre z) (m z) hxy

/-- Geometric positive covers provide all the fibre generators and
separators in the original faithfully flat comparison. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_primeSectionLiftsAndGeometric
    (m : Z (R := R) → ℕ)
    (hLift : ∀ z d, m z ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback (localOpen F A z) (coeff F A z)
        (actualAffineFibreToPrimeLocalization (q F) z) d))
    (hGeo : ∀ z : Z (R := R),
      actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase (geometricFamily F z)
        (actualStableLogarithmicFiniteFrames_arbitraryBase (geometricFamily F z))) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  apply actualStableLogarithmicProj_affinePositiveCover_of_primeSectionLifts F A m hLift
  intro z
  exact actualStableLogarithmicProj_residueAffinePositiveCover_of_geometric_arbitraryBase F A z
    (actualStableLogarithmicFiniteFrames_arbitraryBase (geometricFamily F z)) (hGeo z)

end WP.AlgebraicGeometry.MarkedCurves
