import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFibrePrimeLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneLocalizedFibreNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneAffinePositiveCoverFromFibreNonvanishing

/-! Actual local lifts of residue nonvanishing sections give enough
original global sections for the affine positive-cover criterion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {ι : Type}
  (q : X ⟶ Spec (CommRingCat.of R))
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev coeff (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev Z := Spec (CommRingCat.of R)

private abbrev fibreCoeffs (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (coeff O F) (q.fiberι z)

private abbrev powerFibre (z : Z (R := R)) (d : ℕ) :=
  actualZariskiLinePowerSections (fun i => q.fiberι z ⁻¹ᵁ O i) (fibreCoeffs q O F z) d

private abbrev openFibre (z : Z (R := R)) {d : ℕ} (s : powerFibre q O F z d) :=
  actualZariskiLinePowerSections_nonvanishing (fun i => q.fiberι z ⁻¹ᵁ O i) (fibreCoeffs q O F z) s

private abbrev baseLocalization (z : Z (R := R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime z.asIdeal)))

private abbrev localFirst (z : Z (R := R)) := pullback.fst q (baseLocalization z)

private abbrev localCoeffs (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition O (coeff O F) (localFirst q z)

private abbrev powerLocal (z : Z (R := R)) (d : ℕ) :=
  actualZariskiLinePowerSections (fun i => localFirst q z ⁻¹ᵁ O i) (localCoeffs q O F z) d

private abbrev openLocal (z : Z (R := R)) {d : ℕ} (s : powerLocal q O F z d) :=
  actualZariskiLinePowerSections_nonvanishing (fun i => localFirst q z ⁻¹ᵁ O i)
    (localCoeffs q O F z) s

variable [IsProper q]

/-- A section of the actual prime-localized curve has a global numerator
that restricts to the same nonvanishing open of the actual residue fibre. -/
theorem actualRankOnePowerSections_primeLocalization_fibreNonvanishing
    (hO : iSup O = ⊤) (z : Z (R := R)) {d : ℕ} (s : powerLocal q O F z d) :
    ∃ a : actualZariskiLinePowerSections O (coeff O F) d,
      openFibre q O F z (actualZariskiLinePowerSections_pullback O (coeff O F) (q.fiberι z) d a) =
        actualAffineFibreToPrimeLocalization q z ⁻¹ᵁ openLocal q O F z s := by
  let k := actualAffineFibreToPrimeLocalization q z
  obtain ⟨a, ha⟩ := actualRankOnePowerSections_isLocalization_nonvanishing_after_pullback
    z.asIdeal.primeCompl (IsPullback.of_hasPullback q (baseLocalization z)) O F hO k s
  have h := (actualZariskiLinePowerSections_nonvanishing_pullback O (coeff O F)
    (k ≫ localFirst q z) a).symm.trans ha
  have hk : k ≫ localFirst q z = q.fiberι z := actualAffineFibreToPrimeLocalization_fst q z
  have hp := congrArg (fun f : q.fiber z ⟶ X =>
    f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (coeff O F) a) hk
  exact ⟨a, (actualZariskiLinePowerSections_nonvanishing_pullback O (coeff O F)
    (q.fiberι z) a).trans (hp.symm.trans h)⟩

/-- Generation and point-separation on the original fibres yield a genuine
affine positive cover when their nonvanishing opens lift over the true
local rings of the affine ground. -/
theorem actualRankOneSectionProj_affinePositiveCover_of_primeLocalFibreSections
    (hO : iSup O = ⊤) (m : Z (R := R) → ℕ)
    (hLift : ∀ z d, m z ≤ d → ∀ s : powerFibre q O F z d,
      ∃ t : powerLocal q O F z d,
        actualAffineFibreToPrimeLocalization q z ⁻¹ᵁ openLocal q O F z t = openFibre q O F z s)
    (hGen : ∀ z (x : q.fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : powerFibre q O F z d), x ∈ openFibre q O F z s)
    (hSep : ∀ z (x y : q.fiber z), x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d) (s : powerFibre q O F z d),
        ¬ (x ∈ openFibre q O F z s ↔ y ∈ openFibre q O F z s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (coeff O F) d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (coeff O F) s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O (coeff O F) s := by
  apply actualZariskiLineSectionProj_affinePositiveCover_of_fibreNonvanishing O (coeff O F) q
    (fun i j => (actualOpenFrameTransition O F i j).isUnit) m ?_ hGen hSep
  intro z d hm s
  obtain ⟨t, ht⟩ := hLift z d hm s
  obtain ⟨a, ha⟩ := actualRankOnePowerSections_primeLocalization_fibreNonvanishing q O F hO z t
  exact ⟨a, ha.trans ht⟩

end WP.AlgebraicGeometry.MarkedCurves
