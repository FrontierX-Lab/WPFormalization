import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneAffinePositiveBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicAffinePositiveCoverCech

/-! Affine positive sections of the original fibres give the section
generation and separation needed over the original affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev q := F.prestable.projection
private abbrev O (i : Fin (C F).size) := ((C F).opens i).val
private abbrev u (i j : Fin (C F).size) : Γ(F.prestable.curve, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (C F).frame i j
private abbrev Z := Spec (CommRingCat.of R)
private abbrev P (z : Z (R := R)) (i) := (q F).fiberι z ⁻¹ᵁ O F i
private abbrev v (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition (O F) (u F) ((q F).fiberι z)
private abbrev S (z : Z (R := R)) (d : ℕ) := actualZariskiLinePowerSections (P F z) (v F z) d
private abbrev V (z : Z (R := R)) {d : ℕ} (s : S F z d) :=
  actualZariskiLinePowerSections_nonvanishing (P F z) (v F z) s

private theorem fibreAffine (z : Z (R := R)) (i) : IsAffineOpen (P F z i) := by
  let : IsAffineHom ((q F).fiberι z) := by
    change IsAffineHom (pullback.fst (q F) ((Z (R := R)).fromSpecResidueField z))
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (q F) ((Z (R := R)).fromSpecResidueField z)).flip
      (by infer_instance)
  exact ((C F).opens i).property.preimage ((q F).fiberι z)

omit [IsLocallyNoetherian (Spec (CommRingCat.of R))] in
private theorem fibreProper (z : Z (R := R)) : IsProper ((q F).fiberToSpecResidueField z) := by
  let : IsProper (q F) := F.prestable.proper
  change IsProper (pullback.snd (q F) ((Z (R := R)).fromSpecResidueField z))
  infer_instance

private theorem fibreAffineOverlap (z : Z (R := R)) (i j) :
    IsAffineOpen (P F z i ⊓ P F z j) := by
  let p := (q F).fiberToSpecResidueField z
  let := fibreProper F z
  let : ((q F).fiber z).IsSeparated := ⟨by
    rw [← terminal.comp_from p]
    infer_instance⟩
  exact (fibreAffine F z i).inf (fibreAffine F z j)

private theorem fibreCoeffUnit (z : Z (R := R)) (i j) : IsUnit (v F z i j) :=
  ((actualOpenFrameTransition (O F) (C F).frame i j).isUnit).map
    (((q F).fiberι z).app (O F i ⊓ O F j)).hom

set_option maxHeartbeats 950000 in
-- All hypotheses use the original finite logarithmic frames and true scheme fibres.
/-- Affine positive covers of the actual residue fibres, with the finite
positive Čech criterion, give an affine positive cover of the original family. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_fibreAffinePositiveCover
    (m : Z (R := R) → ℕ)
    (hFin : ∀ z d, m z ≤ d →
      actualRankOnePrimeLocalOrderedCech_positiveFinite (q F) (O F) (C F).frame (C F).covers z d)
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeResidueOrderedCech (q F) (O F) (C F).frame (C F).covers z d))
    (hFibre : ∀ z (x : (q F).fiber z), ∃ (d : ℕ) (_ : 0 < d) (s : S F z d),
      IsAffineOpen (V F z s) ∧ x ∈ V F z s) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  have ha (z : Z (R := R)) (i) : IsAffineOpen (⊤ ⊓ P F z i) := by
    rw [top_inf_eq]
    exact fibreAffine F z i
  have hab (z : Z (R := R)) (i j) : IsAffineOpen (⊤ ⊓ (P F z i ⊓ P F z j)) := by
    rw [top_inf_eq]
    exact fibreAffineOverlap F z i j
  let p (z : Z (R := R)) := (q F).fiberToSpecResidueField z
  let (z : Z (R := R)) : IsProper (p z) := fibreProper F z
  apply actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_primeFibreOrderedCech F m
    hFin hEx
  · intro z x
    obtain ⟨d, hd, hm, s, hs, -⟩ :=
      actualZariskiLinePowerSections_basis_of_affinePositiveSubcover (P F z) (v F z)
        (ha z) (hab z) (fibreCoeffUnit F z) (p z) (hFibre z) (m z)
        (show x ∈ (⊤ : ((q F).fiber z).Opens) from trivial)
    exact ⟨d, hd, hm, s, hs⟩
  · intro z x y hxy
    exact actualZariskiLinePowerSections_separates_of_affinePositiveSubcover (P F z) (v F z)
      (ha z) (hab z) (fibreCoeffUnit F z) (p z) (hFibre z) (m z) hxy

end WP.AlgebraicGeometry.MarkedCurves
