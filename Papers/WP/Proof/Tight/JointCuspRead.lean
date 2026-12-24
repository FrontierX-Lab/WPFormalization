import Papers.WP.Proof.Tight.JointCuspFactor
import Papers.WP.Proof.Tight.JointCuspChoice

/-! Reduction to a local geometric equivalence. One only needs to compare
the shortest parent cuff with the two tight child surfaces. The marked
weight, coset counting rule and integral identity are derived. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspRead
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

def Reads (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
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
      (selected ↔ x.val 0 ≤ L i ∧ y ∈ Set.pi univ (U x)) ∧
      (selected → CuspChoice.Unique C B (j 0) q)

lemma of_iff {X Y : Type*} (S : Set X) (T : Set Y) (x : X) (y : Y)
    (b : Prop) [Decidable b] (h : x ∈ S ↔ b ∧ y ∈ T) :
    S.indicator (fun _ => (1 : ℝ≥0∞)) x =
      (if b then T.indicator (fun _ => 1) else 0) y := by
  by_cases hx : x ∈ S
  · obtain ⟨hb, hy⟩ := h.mp hx
    simp [hx, hb, hy]
  by_cases hb : b
  · have hy : y ∉ T := fun hy => hx (h.mpr ⟨hb, hy⟩)
    simp [hx, hb, hy]
  simp [hx, hb]

set_option maxHeartbeats 1600000 in
-- The canonical source records a single physical chamber for every length face.
theorem aligned (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (F : X₀ ≃ᵐ (Y₀))
    (h : Reads hs i J L hL Slices E C j F) :
    CuspFactor.Aligned hs i J L hL Slices E j F := by
  let M := (S₀).markingGroup
  let _ : Countable (MappingClass (P₀) M) := (S₀).sourceMarkingGroup_countable
  let B := (N₀).family.action (A₀) hA₀
  let G := (N₀).family.coordinates (A₀) hA₀
  let O := (N₀).family.charts (A₀) hA₀
  let e := (N₀).toOriginal (A₀) hA₀
  let S := e ⁻¹' CuspCells.region hs k L (i, J)
  let u := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hu : Measurable u := measurable_const.indicator
    ((CuspCells.region_measurable hs k L hL (i, J)).preimage e.measurable)
  obtain ⟨σ, hσ, hr⟩ := BorderedWP.exists_measurable_mixed_marked_section_of_charts
    (P₀) (A₀) B G O
  obtain ⟨U, hU, ha⟩ := h
  refine ⟨CuspChoice.test C B (j 0) σ u,
    CuspChoice.measurable C B (j 0) σ u O hσ hu, CuspChoice.invariant C B (j 0) σ u,
    ?_, U, hU, ?_⟩
  · apply Filter.Eventually.of_forall
    intro z q hq
    rw [← hq]
    refine (CuspChoice.total C B (j 0) σ u hr q).trans ?_
    by_cases hq' : e (BorderedWP.forgetMarking (P₀) (A₀) q) ∈ CuspCells.region hs k L (i,J)
    · exact (Set.indicator_of_mem (show _ ∈ S from hq') _).trans
        (Set.indicator_of_mem hq' (fun _ => (1 : ℝ≥0∞))).symm
    exact (Set.indicator_of_notMem (show _ ∉ S from hq') _).trans
      (Set.indicator_of_notMem hq' (fun _ => (1 : ℝ≥0∞))).symm
  filter_upwards [ha] with x hx
  filter_upwards [hx] with z hz
  obtain ⟨he, h₁⟩ := hz
  have hh := CuspChoice.indicator C B (j 0) σ hr (F.symm (x, z)) S
    (fun hs' hm => h₁ ⟨hs', hm⟩)
  refine hh.trans ?_
  exact of_iff _ (Set.pi univ (U x)) _ _ (x.val 0 ≤ L i) he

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
      (Reads hs i J L hL Slices E C j F → CuspGluing.CellIntegral hs L k i J) := by
  obtain ⟨E, C, j, F, ι, hCut, hMeasure, hLength, hRep, hInt⟩ :=
    CuspFactor.reduction hs i J L hL Slices l
  exact ⟨E, C, j, F, ι, hCut, hMeasure, hLength, hRep, fun h =>
    hInt (aligned hs i J L hL Slices E C j F h)⟩

end WP.V5.GenuineChildCut.CuspRead
end
