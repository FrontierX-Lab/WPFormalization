import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePowerChartMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections

/-! The projection of a pulled stable family in the ground gradings.
The scalar morphism may be nonflat. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev hu (i j : Fin A.size) := (actualOpenFrameTransition (O F A) A.frame i j).isUnit
private abbrev U := actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A
private abbrev C := actualAffineSectionRing (q F) (O F A) (u F A)
private abbrev positive := actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A

private theorem covers (h : positive F A) :
    actualZariskiLineSectionProj_hasPositiveCover (O F A) (u F A) := by
  intro x
  obtain ⟨d, hd, s, _, hx⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

private theorem comparisonIso (h : positive F A) :
    IsIso (actualZariskiLineSectionProj_comparison (O F A) (u F A) (hu F A) (covers F A h)) := by
  let : IsProper (q F) := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  exact actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover (O F A) (u F A)
    (fun i => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ O F A i)
      rw [top_inf_eq]
      exact (A.opens i).property)
    (fun i j => by
      change IsAffineOpen ((⊤ : F.prestable.curve.Opens) ⊓ (O F A i ⊓ O F A j))
      rw [top_inf_eq]
      exact (A.opens i).property.inf (A.opens j).property)
    (hu F A) (q F) h

variable (T : Type) [CommRing T] [Algebra R T]

private abbrev Y := cartesianStableFamily F (Spec.algebraMap R T)
private abbrev B := actualStableLogarithmicFramesOfBaseChange F A (Spec.algebraMap R T)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1800000 in
-- Transport the equality of transition functions in the inherited frames.
/-- In the original logarithmic reconstruction the first projection
is induced chartwise by one graded homomorphism over the given scalars. -/
theorem exists_actualStableMarkedPowerChartMorphism
    (h : positive F A) (h' : positive (Y F T) (B F A T)) :
    ∃ φ : U F A →+*ᵍ U (Y F T) (B F A T),
      (∀ r : R, φ (algebraMap R (C F A) r) =
        algebraMap T (C (Y F T) (B F A T)) (algebraMap R T r)) ∧
      ActualGradedChartMorphism φ
        ((actualStableLogarithmicGroundProj_reconstruction_arbitraryBase
          (Y F T) (B F A T) h').hom ≫ pullback.fst (q F) (Spec.algebraMap R T) ≫
          (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A h).inv) := by
  let b := Spec.algebraMap R T
  let f := pullback.fst (q F) b
  let D := B F A T
  let G := Y F T
  let hD : IsIso (actualZariskiLineSectionProj_comparison (O G D) (u G D) (hu G D)
    (covers G D h')) := comparisonIso G D h'
  obtain ⟨φ, hφ, hc⟩ := @exists_actualAffinePowerChartMorphism _ _ _ R T _ _ _
    (q F) (q G) f (O F A) (u F A)
    (IsPullback.of_hasPullback (q F) b) (u G D)
    (actualStableLogarithmicFramesOfBaseChange_transition F A b)
    (hu F A) (covers F A h) (hu G D) (covers G D h') hD
  refine ⟨φ, hφ, ?_⟩
  change ActualGradedChartMorphism φ
    (((actualAffineSectionRing_groundProjIso (q G) (O G D) (u G D)).hom ≫
       inv (actualZariskiLineSectionProj_comparison (O G D) (u G D) (hu G D) (covers G D h'))) ≫
       f ≫ actualZariskiLineSectionProj_comparison (O F A) (u F A) (hu F A) (covers F A h) ≫
       (actualAffineSectionRing_groundProjIso (q F) (O F A) (u F A)).inv)
  rw [Category.assoc]
  exact hc

open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

set_option maxRecDepth 7500 in
set_option maxHeartbeats 1700000 in
-- Reconstruct the changed curve in its own frames and identify the ring map literally.
/-- The chosen-frame projection realizes the canonical section pullback
on the inherited scalar test, even for a nonflat algebra. -/
theorem exists_actualStableMarkedChosenPowerChartMorphism
    (h : positive F (C F)) (h' : positive (Y F T) (C (Y F T))) :
    ∃ φ : U F (C F) →+*ᵍ U (Y F T) (C (Y F T)),
      (∀ x, φ x = pull F (Spec.algebraMap R T) x) ∧
      ActualGradedChartMorphism φ
        ((actualStableLogarithmicGroundProj_reconstruction_arbitraryBase
          (Y F T) (C (Y F T)) h').hom ≫ pullback.fst (q F) (Spec.algebraMap R T) ≫
          (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F (C F) h).inv) := by
  let b := Spec.algebraMap R T
  let f := pullback.fst (q F) b
  let G := Y F T
  let D := C G
  let E := C F
  let : IsIso (actualZariskiLineSectionProj_comparison (O G D) (u G D) (hu G D)
    (covers G D h')) := comparisonIso G D h'
  obtain ⟨φ, hφ, hc⟩ := exists_actualPowerChartMorphism_arbitraryFrames (q F) (q G) f
    (O F E) E.frame (O G D) D.frame
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F b)
    E.covers D.covers (covers F E h) (covers G D h')
  refine ⟨φ, hφ, ?_⟩
  change ActualGradedChartMorphism φ
    (((actualAffineSectionRing_groundProjIso (q G) (O G D) (u G D)).hom ≫
       inv (actualZariskiLineSectionProj_comparison (O G D) (u G D) (hu G D) (covers G D h'))) ≫
       f ≫ actualZariskiLineSectionProj_comparison (O F E) (u F E) (hu F E) (covers F E h) ≫
       (actualAffineSectionRing_groundProjIso (q F) (O F E) (u F E)).inv)
  rw [Category.assoc]
  exact hc

end WP.AlgebraicGeometry.MarkedCurves
