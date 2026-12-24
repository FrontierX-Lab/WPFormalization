import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePrimeFibreCechCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicAffinePositiveCover

/-! Finite positive Čech cohomology and original fibre generation and
separation are sufficient for reconstruction of the stable logarithmic Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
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

/-- Concrete positive Čech finiteness, residue exactness and fibre sections
give an affine positive cover of the original stable logarithmic line. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_primeFibreOrderedCech
    (m : Z (R := R) → ℕ)
    (hFin : ∀ z d, m z ≤ d →
      actualRankOnePrimeLocalOrderedCech_positiveFinite (q F) (O F) (C F).frame (C F).covers z d)
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeResidueOrderedCech (q F) (O F) (C F).frame (C F).covers z d))
    (hGen : ∀ z (x : (q F).fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : S F z d), x ∈ V F z s)
    (hSep : ∀ z (x y : (q F).fiber z), x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d) (s : S F z d),
        ¬ (x ∈ V F z s ↔ y ∈ V F z s)) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  let : IsProper (q F) := F.prestable.proper
  let : Flat (q F) := F.prestable.flat
  exact actualRankOneSectionProj_affinePositiveCover_of_primeFibreOrderedCech
    (q F) (O F) (C F).frame (C F).covers (fun i => ((C F).opens i).property) m hFin hEx hGen hSep

/-- For actual stable families over an Artinian affine base, exactness in
positive fibre degrees and suitable original fibre sections suffice for the
affine positive cover, including over nonreduced Artinian rings. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_artinian
    [IsArtinianRing R] (m : Z (R := R) → ℕ)
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeResidueOrderedCech (q F) (O F) (C F).frame (C F).covers z d))
    (hGen : ∀ z (x : (q F).fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : S F z d), x ∈ V F z s)
    (hSep : ∀ z (x y : (q F).fiber z), x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d) (s : S F z d),
        ¬ (x ∈ V F z s ↔ y ∈ V F z s)) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  let : IsProper (q F) := F.prestable.proper
  let : Flat (q F) := F.prestable.flat
  exact actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_primeFibreOrderedCech
    F m (fun z d h => actualRankOnePrimeLocalOrderedCech_positiveFinite_of_artinian
      (q F) (O F) (C F).frame (C F).covers (fun i => ((C F).opens i).property) z d (hEx z d h))
    hEx hGen hSep

end WP.AlgebraicGeometry.MarkedCurves
