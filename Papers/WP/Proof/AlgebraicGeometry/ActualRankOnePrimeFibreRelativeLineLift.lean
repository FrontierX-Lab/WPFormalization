import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePrimeFibreCechCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLinePowerResidueLift

/-! Finite relative projective-line projections give actual prime-local
lifts from native residue H¹ vanishing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {a : ℕ}
  (q : X ⟶ Spec (CommRingCat.of R))
  (O : Fin a → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev Z := Spec (CommRingCat.of R)
private abbrev A (z : Z (R := R)) := Localization.AtPrime z.asIdeal
private abbrev K (z : Z (R := R)) := z.asIdeal.ResidueField
private abbrev baseLocalization (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (A z)))
private abbrev locFirst (z : Z (R := R)) := pullback.fst q (baseLocalization z)
private abbrev locSecond (z : Z (R := R)) := pullback.snd q (baseLocalization z)
private abbrev locFibre (z : Z (R := R)) := actualAffineFibreToPrimeLocalization q z
private abbrev resSecond (z : Z (R := R)) :=
  q.fiberToSpecResidueField z ≫ Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) z).inv
private abbrev locOpen (z : Z (R := R)) (i : Fin a) := locFirst q z ⁻¹ᵁ O i
private abbrev locModule (z : Z (R := R)) := (Scheme.Modules.pullback (locFirst q z)).obj M
private abbrev locFrame (hO : iSup O = ⊤) (z : Z (R := R)) :=
  actualRankOneFrame_pullback O F (locFirst q z) (Iso.refl (locModule (M := M) q z)) hO
private abbrev baseCoeff (i j : Fin a) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev locCoeff (hO : iSup O = ⊤) (z : Z (R := R)) (i j : Fin a) :
    Γ(pullback q (baseLocalization z), locOpen q O z i ⊓ locOpen q O z j) :=
  actualOpenFrameTransition (locOpen q O z) (locFrame q O F hO z) i j
private abbrev locOriginalCoeff (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (baseCoeff O F) (locFirst q z)
private abbrev resCoeff (hO : iSup O = ⊤) (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition (locOpen q O z) (locCoeff q O F hO z) (locFibre q z)
private abbrev resOpen (z : Z (R := R)) (i : Fin a) := locFibre q z ⁻¹ᵁ locOpen q O z i
private abbrev fibreCoeff (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (baseCoeff O F) (q.fiberι z)
private abbrev fibreOpen (z : Z (R := R)) (i : Fin a) := q.fiberι z ⁻¹ᵁ O i
private abbrev fibreSection (z : Z (R := R)) (d : ℕ) :=
  actualZariskiLinePowerSections (fibreOpen q O z) (fibreCoeff q O F z) d
private abbrev fibreNonvanishing (z : Z (R := R)) {d : ℕ} (s : fibreSection q O F z d) :=
  actualZariskiLinePowerSections_nonvanishing (fibreOpen q O z) (fibreCoeff q O F z) s

variable [Flat q]

variable {B : Type} [Field B]

set_option maxHeartbeats 1050000 in
-- The intermediary pullbacks preserve the original section and its nonvanishing locus.
/-- A finite relative projective-line projection on the original prime-local
curve gives its actual fibre lifts once native residue H¹ vanishes. -/
theorem actualRankOnePowerSections_primeLocalFibreLift_of_finiteRelativeLine
    (hO : iSup O = ⊤) (z : Z (R := R)) (d : ℕ) (ρ : Polynomial B →+* A z)
    (f : pullback q (baseLocalization z) ⟶ Line B (A z) ρ) [IsFinite f]
    (hOver : f ≫ toBase B (A z) ρ = locSecond q z)
    [HasExt.{0} (AdditiveSheaves (q.fiber z))]
    (hH1 : Subsingleton (((SheafOfModules.toSheaf (q.fiber z).ringCatSheaf).obj
      (actualZariskiGluedLine (resOpen q O z)
        (fun i j => resCoeff q O F hO z i j ^ d))).H 1))
    (s : fibreSection q O F z d) :
    ∃ t : actualZariskiLinePowerSections (locOpen q O z) (locOriginalCoeff q O F z) d,
      locFibre q z ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing
        (locOpen q O z) (locOriginalCoeff q O F z) t = fibreNonvanishing q O F z s := by
  let j := locFirst q z
  let g := locFibre q z
  let W := locOpen q O z
  let E := locFrame q O F hO z
  have hW : iSup W = ⊤ := j.iSup_preimage_eq_top hO
  let : Flat (f ≫ toBase B (A z) ρ) := by rw [hOver]; infer_instance
  have hCart :
      IsPullback g (resSecond q z) (f ≫ toBase B (A z) ρ)
        (Spec.map (CommRingCat.ofHom (algebraMap (A z) (K z)))) := by
    rw [hOver]
    exact actualAffineFibreToPrimeLocalization_isPullback q z
  have hLift := actualFiniteRelativeProjectiveLine_powerSections_liftResidue f W E
    hCart d hW hH1
  have hComp : g ≫ j = q.fiberι z := actualAffineFibreToPrimeLocalization_fst q z
  obtain ⟨t, ht⟩ := actualRankOnePowerSections_nonvanishing_of_intermediateLift
    O F W E (Iso.refl (locModule (M := M) q z)) hComp hO hW hLift s
  have hFrame : locCoeff q O F hO z = locOriginalCoeff q O F z :=
    actualRankOneFrame_pullback_transition O F j (Iso.refl (locModule (M := M) q z)) hO
  obtain ⟨a₀, ha₀⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq W hFrame t
  exact ⟨a₀, by rw [ha₀]; exact ht⟩

/-- Finite relative line projections on all original prime localizations,
eventual residue native H¹ vanishing, and original positive sections
which generate and separate yield an actual affine positive cover. -/
theorem actualRankOneSectionProj_affinePositiveCover_of_primeFiniteRelativeLines [IsProper q]
    (hO : iSup O = ⊤) (m : Z (R := R) → ℕ)
    (ρ : ∀ z : Z (R := R), Polynomial B →+* A z)
    (hMap : ∀ z : Z (R := R), ∃ f : pullback q (baseLocalization z) ⟶ Line B (A z) (ρ z),
      IsFinite f ∧ f ≫ toBase B (A z) (ρ z) = locSecond q z)
    (hH1 : ∀ (z : Z (R := R)) (d : ℕ), m z ≤ d →
      let := WP.AlgebraicGeometry.ProjectiveH1.structureHasExt (q.fiber z)
      Subsingleton (((SheafOfModules.toSheaf (q.fiber z).ringCatSheaf).obj
        (actualZariskiGluedLine (resOpen q O z)
          (fun i j => resCoeff q O F hO z i j ^ d))).H 1))
    (hGen : ∀ z (x : q.fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : fibreSection q O F z d), x ∈ fibreNonvanishing q O F z s)
    (hSep : ∀ z (x y : q.fiber z), x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d) (s : fibreSection q O F z d),
        ¬ (x ∈ fibreNonvanishing q O F z s ↔ y ∈ fibreNonvanishing q O F z s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (baseCoeff O F) d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (baseCoeff O F) s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O (baseCoeff O F) s := by
  apply actualRankOneSectionProj_affinePositiveCover_of_primeLocalFibreSections
    q O F hO m ?_ hGen hSep
  intro z d hd s
  obtain ⟨f, hFin, hOver⟩ := hMap z
  let : IsFinite f := hFin
  let := WP.AlgebraicGeometry.ProjectiveH1.structureHasExt (q.fiber z)
  exact actualRankOnePowerSections_primeLocalFibreLift_of_finiteRelativeLine
    q O F hO z d (ρ z) f hOver (hH1 z d hd) s

end WP.AlgebraicGeometry.MarkedCurves
