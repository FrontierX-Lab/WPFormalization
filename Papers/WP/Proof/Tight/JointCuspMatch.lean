import Papers.WP.Proof.Tight.JointCuspNoTie

/-! Reduction of a labelled WP integral to a geometric equivalence
between one parent cell and two tight children. All uniqueness and
weight claims are proved for the original marked source. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspMatch
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g p k : ℕ} (hs : Stable g p) (i : Fin p) (J : Finset (Fin k))
  (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) (Slices : ClassicalBorderedSlices W₀)

local notation "D" => cut g i J
local notation "nn" => p + (k + 1)
local notation "hg₀" => CuspCells.more_stable k hs
local notation "hA₀" => append_nonneg L hL (k + 1)
local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "S₀" => (W₀).typeData g nn hg₀
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g nn hg₀
local notation "X₀" => BorderedWP.MarkedClass (P₀) (A₀)
local notation "Y₀" => PositiveLengths 1 × ((Fin 1 → ℝ) × CutFNPositiveChildren (D))

def Matches (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (F : X₀ ≃ᵐ (Y₀)) : Prop :=
  let B := (N₀).family.action (A₀) hA₀
  let S := (N₀).toOriginal (A₀) hA₀ ⁻¹' CuspCells.region hs k L (i, J)
  let μ : Measure ((Fin 1 → ℝ) × CutFNPositiveChildren (D)) :=
    MeasureTheory.volume.prod (Measure.pi fun c => positiveCoordinateMeasure
      ((D).genus c) ((D).boundaryCount c))
  ∃ U : ∀ x c, Set (CuspKernel.Child g i J L x c),
    (∀ x, CuspKernel.Pieces g i J L x (U x)) ∧
    ∀ᵐ x ∂positiveLengthMeasure, ∀ᵐ z ∂μ,
      let q := F.symm (x, z)
      let selected := BorderedWP.forgetMarking (P₀) _ q ∈ S ∧ CuspChoice.Minimal C B (j 0) q
      let y := fun c =>
        let T := Slices.typeSource _ _ (stable g i J hs c)
        let h := inherited_nonneg g i J L hL x c
        T.originalChildQuotient _ h ((T.family.coordinates _ h).chart.symm (z.2 c))
      selected ↔ x.val 0 ≤ L i ∧ y ∈ Set.pi univ (U x)

set_option maxHeartbeats 3000000 in
-- Keep the inherited labels of the canonical positive source throughout the chart.
set_option maxRecDepth 6400 in
-- Both child chambers depend on the chosen length face.
theorem reduction (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    let K := fun c => (W₀).typeData _ _ (stable g i J hs c)
    ∃ (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
      (j : Fin 1 ↪ Fin (pantsDimension g nn)) (F : X₀ ≃ᵐ (Y₀))
      (ι : ∀ c : Fin 2, Deck (K c).reference.val →* Deck (R₀).val),
      (let a := (actualReferencePantsCut (R₀) l (P₀) E).classes ∘ j
       let T := actualReferencePantsCut (R₀) l (P₀) E
       Nonempty ((cutData l.group a (T.injective.comp j.injective)
         (fun r => T.simple (j r)) (fun r s h => T.disjoint (j r) (j s) (j.injective.ne h))
         (actual_reference_native_finite_area (R₀) l)
         (peripheralCuspClassEquiv (R₀).val l (P₀))).Isomorphism (D))) ∧
      MeasurePreserving F (BorderedWP.markedFNMeasure ((N₀).family.coordinates (A₀) hA₀))
        (positiveLengthMeasure.prod (MeasureTheory.volume.prod
          (Measure.pi fun c => positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)))) ∧
      (∀ q r, (F q).1.val r = (C.chart q).val.1 (j r)) ∧
      (∀ (ρ : BorderedWP.MarkedRepresentation (P₀) (A₀)) (c : Fin 2),
        let y := F (BorderedWP.toMarkedClass ρ)
        let A := CuspKernel.lengths g i J L y.1 c
        ∃ (hA : ∀ r, 0 ≤ A r) (σ : BorderedWP.MarkedRepresentation (K c).referencePeripheral A),
          σ.val = restrictMarkedHolonomy (ι c) ρ.val ∧
          ((Slices.typeSource _ _ (stable g i J hs c)).family.coordinates A hA).chart
            (BorderedWP.toMarkedClass σ) = y.2.2 c) ∧
      (Matches hs i J L hL Slices E C j F → CuspGluing.CellIntegral hs L k i J) := by
  obtain ⟨E, C, j, F, ι, hCut, hMeasure, hLength, hRep, hInt⟩ :=
    CuspRead.reduction hs i J L hL Slices l
  refine ⟨E, C, j, F, ι, hCut, hMeasure, hLength, hRep, ?_⟩
  rintro ⟨U, hU, h⟩
  apply hInt
  refine ⟨U, hU, ?_⟩
  have hu := CuspNoTie.almost_everywhere (hg₀) Slices (A₀) (hA₀) l E C j
    (show (D).components = 2 from rfl) hCut
  have hF := MeasurePreserving.symm F hMeasure
  rw [← hF.map_eq] at hu
  let _ (c : Fin (D).components) :
      SigmaFinite (positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]
      infer_instance)
  have h' := Measure.ae_ae_of_ae_prod (ae_of_ae_map F.symm.measurable.aemeasurable hu)
  filter_upwards [h, h'] with x hx hx'
  filter_upwards [hx, hx'] with z hz hz'
  exact ⟨hz, fun _ => hz'⟩

end WP.V5.GenuineChildCut.CuspMatch
end
