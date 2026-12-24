import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFinitePantsCoverMass

/-! The fixed-length auxiliary measure source takes its finite field from
the actual chart cover of each original labelled physical length face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.BoundaryRelabelProposal
open WP.V5.Local.Joint

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {g n : ℕ} {st : WP.Stable g n} (S : ClassicalWPTypeSource SB g n st)

local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup

/-- Construct the existing auxiliary family from the actual fixed-length
orbifold charts and finite geometric marked pants covers. The finite-volume
field is proved by those covers on the same underlying measure. -/
def ClassicalAuxiliaryFamily.ofActualMeasuredPantsCovers
    (coordinates : ∀ (L : Fin n → ℝ), (∀ i, 0 ≤ L i) → ClassicalFNCoordinates S.pants L)
    (action : ∀ (L : Fin n → ℝ), (∀ i, 0 ≤ L i) → InversePrecompositionAction P L M)
    (measure : ∀ (L : Fin n → ℝ), (∀ i, 0 ≤ L i) → Measure (Moduli P L))
    (charts : ∀ L hL, OrbifoldMeasureCharts P (coordinates L hL) M (action L hL) (measure L hL))
    (Z : ZeroSliceIdentification P)
    (hCoord : ∀ x : MarkedClass P (fun _ => 0),
      (coordinates (fun _ => 0) (fun _ => le_rfl)).chart x = S.fn.chart (Z.marked x))
    (hAction : ∀ (a : MappingClass P M) (x : MarkedClass P (fun _ => 0)),
      Z.marked (move P (fun _ => 0) (action (fun _ => 0) (fun _ => le_rfl)) a x) =
        WPSource.move P S.markingAction a (Z.marked x))
    (hMeasure : MeasurePreserving (S.moduli ∘ Z.moduli)
      (measure (fun _ => 0) (fun _ => le_rfl)) (G.wpMeasure g n (fun _ => 0)))
    (hCovers : ∀ L hL,
      ∃ (I : Type u) (_ : Finite I) (D : I → ReferencePants S.reference P g)
        (_F₀ : ∀ i, MeasurablePhysicalFNCoordinates (D i) (fun _ => 0))
        (F : ∀ i, MeasurablePhysicalFNCoordinates (D i) L) (bound : I → ℝ),
        (∀ i, (F i).measure = markedFNMeasure (coordinates L hL)) ∧
        ∀ p : Moduli P L, ∃ (i : I) (x : MarkedClass P L),
          forgetMarking P L x = p ∧ ∀ j, ((F i).chart x).val.1 j ≤ bound i) :
    ClassicalAuxiliaryFamily S where
  coordinates := coordinates
  action := action
  measure := measure
  finite L hL := by
    obtain ⟨I,hI,D,F₀,F,bound,hSame,hCover⟩ := hCovers L hL
    let : Finite I := hI
    exact actual_bordered_orbifold_measure_finite_of_measurable_pants_cover
      (coordinates L hL) (charts L hL) D F₀ F Z (action (fun _ => 0) (fun _ => le_rfl))
      bound hSame hCover
  charts := charts
  zero := Z
  zero_coordinates := hCoord
  zero_action := hAction
  zero_measure := hMeasure

end WP.V5.Local.BorderedWP
