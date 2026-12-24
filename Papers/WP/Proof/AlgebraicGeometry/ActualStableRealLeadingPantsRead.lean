import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAllPants

/-! The adapted readout comes directly from pants axes carrying the two gap words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



open WP.External.HyperbolicPacking WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers


open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open BasedPair
variable {P : S.Decomposition} (F : BorderedWP.ClassicalFNCoordinates P S.L)
    {D : MulticurveCutData S.n r} (slot : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ CutFNChildSlot D)

def fnRead (P : S.Decomposition) (F : BorderedWP.ClassicalFNCoordinates P S.L)
    (D : MulticurveCutData S.n r) (slot : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ CutFNChildSlot D) :
    S.X → PositiveLengths r × Raw D :=
  (cutFNPositiveCoordinates D slot) ∘ F.chart

def cutAxis (P : S.Decomposition) (D : MulticurveCutData S.n r)
    (slot : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ CutFNChildSlot D) (j : Fin r) :=
  (P.axis (slot.symm (.inl j))).deck

theorem read_axis (ρ : S.Reps) (j : Fin r) {a : Deck S.Source.val}
    (h : pslConjugateOrInverse a (cutAxis P D slot j)) :
    (fnRead P F D slot (BorderedWP.toMarkedClass ρ)).1.val j = physicalLength (ρ.val.hom a) := by
  have he : (fnRead P F D slot (BorderedWP.toMarkedClass ρ)).1.val j =
      physicalLength (ρ.val.hom (cutAxis P D slot j)) :=
    F.actualLength ρ (slot.symm (.inl j))
  rw [he]
  obtain ⟨c,h|h⟩ := h
  · rw [h,map_mul,map_mul,map_inv,physicalLength_conjugate]
  rw [h,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,BasedPair.length_inv]

def fromPants {V : LengthView μ r} {pr : ℝ × ℝ → E} {w : S.Words}
    (h : ∀ y : S.X, V.read (fnRead P F D slot y).1 = pr (readWords (S := S) y w)) :
    Adapted S V w pr where
  D := D
  base := F.chart.toMeasurableEquiv
  adapted := chart_preserving F
  slot := slot
  read := fnRead P F D slot
  measurable := (cutFNPositiveCoordinates D slot).measurable.comp F.chart.continuous.measurable
  sign _ := 1
  oriented _ := Or.inl rfl
  lengths p := by
    change ((cutFNPositiveCoordinates D slot).symm
      (cutFNPositiveCoordinates D slot (F.chart (F.chart.symm p)))).val.1 = _
    rw [F.chart.apply_symm_apply,MeasurableEquiv.symm_apply_apply]
  twists := by
    have he (p : PositiveFNDomain S.g S.n) :
        ((cutFNPositiveCoordinates D slot).symm ∘ fnRead P F D slot ∘
          F.chart.toMeasurableEquiv.symm) p = p := by
      change (cutFNPositiveCoordinates D slot).symm
        (cutFNPositiveCoordinates D slot (F.chart (F.chart.symm p))) = _
      rw [F.chart.apply_symm_apply,MeasurableEquiv.symm_apply_apply]
    intro q p j t
    dsimp only [q]
    rw [he,he,one_mul]
  words := h

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
