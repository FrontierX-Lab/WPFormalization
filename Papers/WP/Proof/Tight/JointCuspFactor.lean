import Papers.WP.Proof.Tight.JointCuspKernel

/-! Reduction of the physical integral identity to a marked gluing test.
The parent orbit sum and the readout from both child chambers are the only
pointwise requirements. All measures here are the original WP measures. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspFactor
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

def Aligned (E : ReferencePants (R₀) (P₀) g) (j : Fin 1 ↪ Fin (pantsDimension g nn))
    (F : X₀ ≃ᵐ (Y₀)) : Prop :=
  let M := (S₀).markingGroup
  let B := (N₀).family.action (A₀) hA₀
  let H := referenceOrderedTupleStabilizer M (fun _ : Fin 1 => (E.axis (j 0)).deck)
  let ν := (N₀).family.measure (A₀) hA₀
  let μ : Measure ((Fin 1 → ℝ) × CutFNPositiveChildren (D)) :=
    MeasureTheory.volume.prod (Measure.pi fun c => positiveCoordinateMeasure
    ((D).genus c) ((D).boundaryCount c))
  let u := (CuspCells.region hs k L (i, J)).indicator (fun _ => (1 : ℝ≥0∞))
  ∃ (t : X₀ → ℝ≥0∞), Measurable t ∧
    (∀ (r : H) (x : X₀), t (BorderedWP.move (P₀) _ B r.val x) = t x) ∧
    (∀ᵐ z ∂ν, ∀ x, BorderedWP.forgetMarking (P₀) _ x = z →
      (∑' c : MappingClass (P₀) M ⧸ H, t (BorderedWP.move (P₀) _ B c.out⁻¹ x)) =
        u ((N₀).toOriginal (A₀) hA₀ z)) ∧
    ∃ U : ∀ x c, Set (CuspKernel.Child g i J L x c),
      (∀ x, CuspKernel.Pieces g i J L x (U x)) ∧
      ∀ᵐ x ∂positiveLengthMeasure, ∀ᵐ z ∂μ,
      t (F.symm (x,z)) = CuspKernel.test g i J L x (U x) (fun c =>
        let C := Slices.typeSource _ _ (stable g i J hs c)
        let h := inherited_nonneg g i J L hL x c
        C.originalChildQuotient _ h ((C.family.coordinates _ h).chart.symm (z.2 c)))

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
      (Aligned hs i J L hL Slices E j F → CuspGluing.CellIntegral hs L k i J) := by
  let b : LengthFace nn {r | (A₀) r = 0} :=
    ⟨(A₀), fun r => ⟨fun h => h, fun h => lt_of_le_of_ne ((hA₀) r) (Ne.symm h)⟩⟩
  obtain ⟨E, C, j, F, ι, hCut, hMeasure, hLength, hRep, hInt⟩ :=
    CuspUnfold.disintegration W₀ Slices (D) (stable g i J hs) hg₀
      (connected g i J) (CuspShore.euler g i J) l b
  refine ⟨E, C, j, F, ι, hCut, hMeasure, hLength, hRep, ?_⟩
  rintro ⟨t, ht, hi, hCount, U, hU, hChild⟩
  let u := (CuspCells.region hs k L (i, J)).indicator (fun _ => (1 : ℝ≥0∞))
  let e := (N₀).toOriginal (A₀) hA₀
  obtain ⟨hm, hv⟩ := hInt t ht hi (u ∘ e) hCount
    (fun x => CuspKernel.test g i J L x (U x))
    (fun x => CuspKernel.measurable_test g i J L hs (hU x))
    (inherited_nonneg g i J L hL) hChild
  rw [CuspShore.orientation, Nat.cast_one, one_mul] at hv
  have hu : Measurable u := measurable_const.indicator
    (CuspCells.region_measurable hs k L hL (i, J))
  have he := ((N₀).measure_preserving (A₀) hA₀).lintegral_comp hu
  change (∫⁻ z, (u ∘ e) z ∂(N₀).family.measure (A₀) hA₀) =
    ∫⁻ X, u X ∂actualWPModuliMeasure g nn (A₀) at he
  rw [he] at hv
  unfold u at hv
  rw [lintegral_indicator (CuspCells.region_measurable hs k L hL (i, J)),
    setLIntegral_one] at hv
  exact (congrArg ENNReal.toReal hv).trans (CuspKernel.integral g i J L hs hL hU hm)

end WP.V5.GenuineChildCut.CuspFactor
end
