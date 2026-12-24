import Papers.WP.Proof.Tight.JointCuspType
import Papers.WP.Proof.Tight.JointCuspMatch

/-! A pointwise criterion for membership of the shortest-cuff cell.
The real lengths are measured in the actual moduli surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspValue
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

open CuspChoice

local notation "B₀" => (N₀).family.action (A₀) hA₀
local notation "M₀" => (S₀).markingGroup

set_option maxHeartbeats 1700000 in
-- The chosen marking and the measurable section represent one moduli point.
include Slices in
theorem witness
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j)
    (x : X₀) (X : actualWPModuli g nn (A₀))
    (hX : BorderedWP.forgetMarking (P₀) (A₀) x = actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X)
     :
    ∃ c : Cycle (P₀), CuspCells.candidate hs k (i, J) c ∧
      CuspCells.length hs k L c X = (radius C (j 0) x) := by
  classical
  let M := (M₀)
  let y := marking g nn (A₀) X
  have hy : BorderedWP.forgetMarking (P₀) (A₀) y =
      actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X :=
    (exists_marking g nn hg₀ (A₀) hA₀).choose_spec.2 X
  let b := (E.axis (j 0)).deck
  let f := fun z : ℝ => if z = (radius C (j 0) x) then (1 : ℝ≥0∞) else 0
  have hf : referenceOrbitLengthTest M b f (BorderedWP.forgetMarking (P₀) (A₀) y) ≠ 0 := by
    rw [hy, ← hX]
    unfold b
    rw [positive_orbit_test_as_coset_sum M C (B₀) (j 0) f x, ne_eq, ENNReal.tsum_eq_zero]
    obtain ⟨d, hd⟩ := has_self C (B₀) (j 0) x
    intro hz
    exact one_ne_zero ((ite_eq_left hd).symm.trans (hz d))
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep y
  have he : BorderedWP.toMarkedClass ρ = y := hρ
  rw [← he] at hf
  change referenceOrbitLengthTest M b f (BorderedWP.toModuli ρ) ≠ 0 at hf
  rw [referenceOrbitLengthTest_toModuli, ne_eq, ENNReal.tsum_eq_zero, not_forall] at hf
  obtain ⟨w, hw⟩ := hf
  have hc : referenceWordLength ρ w.val = (radius C (j 0) x) := by
    by_contra hn
    exact hw (ite_eq_right hn)
  obtain ⟨w, d, hd⟩ := w
  obtain ⟨T, hT⟩ := exists_actual_geometric_marking_pants_image l E d.val
    ((M.geometric_mem d.val).mp d.property)
  have hw' : referenceUnorientedWord (T.axis (j 0)).deck = w := by
    rw [hT]
    exact hd
  let c : Cycle (P₀) := ⟨w, Or.inr ⟨T.axis (j 0), hw', T.simple (j 0)⟩⟩
  refine ⟨c, (CuspType.iff_orbit hs i J E j hJ c).mpr ⟨d, hd⟩, ?_⟩
  change cycleLength y c = _
  rw [← he, cycleLength_interior ρ c (CuspBounds.interior _ c hw')]
  exact hc

def First (t : ℝ) (X : actualWPModuli g nn (A₀)) : Prop :=
  X ∈ admissible g nn (A₀) (p + 1) ∧ t ≤ L i ∧
    ∀ v : Fin p × Finset (Fin k), ∀ c ∈ CuspType.short hs v.1 v.2 L X,
      t ≤ CuspCells.length hs k L c X ∧
      (CuspCells.rank v < CuspCells.rank (i, J) → t < CuspCells.length hs k L c X)

set_option maxHeartbeats 1300000 in
-- All lengths have physical units, so no normalization enters the comparison.
theorem score
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j)
    (x : X₀) (X : actualWPModuli g nn (A₀))
    (hX : BorderedWP.forgetMarking (P₀) (A₀) x = actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X)
    (h : (radius C (j 0) x) ≤ L i) (hm : Minimal C (B₀) (j 0) x) :
    CuspCells.value hs k L (i, J) X = ENNReal.ofReal (radius C (j 0) x) := by
  obtain ⟨c, hc, he⟩ := witness hs i J L hL Slices E C j hJ x X hX
  have hc' : c ∈ CuspType.short hs i J L X :=
    ⟨hc, he.symm ▸ (show (radius C (j 0) x) ∈ Ioc 0 (L i) from ⟨(C.chart x).property (j 0), h⟩)⟩
  refine le_antisymm ((CuspType.value_le hs i J L X c hc').trans_eq
    (congrArg ENNReal.ofReal he)) ?_
  unfold CuspCells.value CuspCells.score
  apply le_iInf
  intro d
  split
  · rename_i hd
    obtain ⟨u, hu⟩ := CuspBounds.competitor hs i J L hL Slices E C j hJ x X hX d hd.1
    exact ENNReal.ofReal_le_ofReal ((hm u).trans_eq hu)
  exact le_top

set_option maxHeartbeats 1800000 in
-- Any lower-ranked competitor must be strictly longer.
theorem first
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j)
    (x : X₀) (X : actualWPModuli g nn (A₀))
    (hX : BorderedWP.forgetMarking (P₀) (A₀) x = actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X)
    (h : X ∈ CuspCells.region hs k L (i, J))
    (hm : Minimal C (B₀) (j 0) x) :
    First hs i J L (radius C (j 0) x) X := by
  have h₀ := CuspBounds.bound hs i J L hL Slices E C j hJ x X hX h hm
  have h₁ := score hs i J L hL Slices E C j hJ x X hX h₀ hm
  refine ⟨((CuspCells.finite_iff hs k L X).mp h.1).1, h₀, ?_⟩
  intro v c hc
  have h₂ := CuspType.value_le hs v.1 v.2 L X c hc
  constructor
  · have h₃ := h₁.symm.trans_le ((h.2.1 v).trans h₂)
    exact (ENNReal.ofReal_le_ofReal_iff hc.2.1.le).mp h₃
  intro hv
  have h₃ := h₁.symm.trans_lt ((h.2.2 v hv).trans_le h₂)
  exact lt_of_not_ge fun hge => h₃.not_ge (ENNReal.ofReal_le_ofReal hge)

set_option maxHeartbeats 2300000 in
-- The bounds imply minimality over all cosets and select the correct cell.
theorem selected
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j)
    (x : X₀) (X : actualWPModuli g nn (A₀))
    (hX : BorderedWP.forgetMarking (P₀) (A₀) x = actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X)
    (h : First hs i J L (radius C (j 0) x) X) :
    X ∈ CuspCells.region hs k L (i, J) ∧ Minimal C (B₀) (j 0) x := by
  have hm : Minimal C (B₀) (j 0) x := by
    intro d
    let y := move (E := E) (B₀) (j 0) d x
    have hy := (forget_move (E := E) (B₀) (j 0) d x).trans hX
    by_cases h₀ : radius C (j 0) y ≤ L i
    · obtain ⟨c, hc, he⟩ := witness hs i J L hL Slices E C j hJ y X hy
      have hc' : c ∈ CuspType.short hs i J L X :=
        ⟨hc, he.symm ▸ (show radius C (j 0) y ∈ Ioc 0 (L i) from
          ⟨(C.chart y).property (j 0), h₀⟩)⟩
      exact (h.2.2 (i, J) c hc').1.trans_eq he
    exact h.2.1.trans (le_of_not_ge h₀)
  have hs₀ := score hs i J L hL Slices E C j hJ x X hX h.2.1 hm
  have hp (v : Fin p × Finset (Fin k)) :
      ENNReal.ofReal (radius C (j 0) x) ≤ CuspCells.value hs k L v X ∧
      (CuspCells.rank v < CuspCells.rank (i, J) →
        ENNReal.ofReal (radius C (j 0) x) < CuspCells.value hs k L v X) := by
    rcases lt_or_eq_of_le (le_top : CuspCells.value hs k L v X ≤ ⊤) with hf | hf
    · obtain ⟨c, hc, he⟩ := CuspType.attained hs v.1 v.2 L hL Slices X hf
      change CuspCells.value hs k L v X = _ at he
      rw [he]
      obtain ⟨ha, hb⟩ := h.2.2 v c hc
      exact ⟨ENNReal.ofReal_le_ofReal ha, fun hv =>
        (ENNReal.ofReal_lt_ofReal_iff hc.2.1).mpr (hb hv)⟩
    rw [hf]
    exact ⟨le_top, fun _ => ENNReal.ofReal_lt_top⟩
  refine ⟨⟨(CuspCells.finite_iff hs k L X).mpr ⟨h.1, (i, J),
    hs₀.trans_lt ENNReal.ofReal_lt_top⟩, ?_, ?_⟩, hm⟩
  · exact fun v => hs₀.trans_le (hp v).1
  exact fun v hv => hs₀.trans_lt ((hp v).2 hv)

def Fits (F : X₀ ≃ᵐ (Y₀)) : Prop :=
  let f := (N₀).toOriginal (A₀) hA₀
  let μ : Measure ((Fin 1 → ℝ) × CutFNPositiveChildren (D)) :=
    MeasureTheory.volume.prod (Measure.pi fun c => positiveCoordinateMeasure
      ((D).genus c) ((D).boundaryCount c))
  ∃ U : ∀ x c, Set (CuspKernel.Child g i J L x c),
    (∀ x, CuspKernel.Pieces g i J L x (U x)) ∧
    ∀ᵐ x ∂positiveLengthMeasure, x.val 0 ≤ L i → ∀ᵐ z ∂μ,
      let q := F.symm (x, z)
      let X := f (BorderedWP.forgetMarking (P₀) (A₀) q)
      let y := fun c =>
        let T := Slices.typeSource _ _ (stable g i J hs c)
        let h := inherited_nonneg g i J L hL x c
        T.originalChildQuotient _ h ((T.family.coordinates _ h).chart.symm (z.2 c))
      CuspValue.First hs i J L (x.val 0) X ↔ y ∈ Set.pi univ (U x)

set_option maxHeartbeats 2000000 in
-- Identify the minimum on the original surface itself.
lemma selection_iff (he : (N₀).toOriginal (A₀) hA₀ =
      (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm)
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j)
    (F : X₀ ≃ᵐ (Y₀)) (hF : ∀ q r, (F q).1.val r = (C.chart q).val.1 (j r))
    (x : PositiveLengths 1) (z : (Fin 1 → ℝ) × CutFNPositiveChildren (D)) :
    let q := F.symm (x, z)
    let X := (N₀).toOriginal (A₀) hA₀ (BorderedWP.forgetMarking (P₀) (A₀) q)
    X ∈ CuspCells.region hs k L (i, J) ∧
      CuspChoice.Minimal C ((N₀).family.action (A₀) hA₀) (j 0) q ↔
    CuspValue.First hs i J L (x.val 0) X := by
  intro q X
  have hX : BorderedWP.forgetMarking (P₀) (A₀) q =
      actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀ X := by
    dsimp only [X]
    rw [he]
    exact ((actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).apply_symm_apply _).symm
  have ht : x.val 0 = CuspChoice.radius C (j 0) q := by
    have h := hF q 0
    dsimp only [q] at h
    rw [F.apply_symm_apply] at h
    exact h
  rw [ht]
  exact ⟨fun h => CuspValue.first hs i J L hL Slices E C j hJ q X hX h.1 h.2,
    CuspValue.selected hs i J L hL Slices E C j hJ q X hX⟩

set_option maxHeartbeats 2000000 in
-- Outside the physical range, no point can be selected.
lemma matches_of_fits (he : (N₀).toOriginal (A₀) hA₀ =
      (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm)
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin 1 ↪ Fin (pantsDimension g nn)) (hJ : CuspBounds.Labelled i J E j)
    (F : X₀ ≃ᵐ (Y₀)) (hF : ∀ q r, (F q).1.val r = (C.chart q).val.1 (j r))
    (h : Fits hs i J L hL Slices F) :
    CuspMatch.Matches hs i J L hL Slices E C j F := by
  obtain ⟨U, hU, hu⟩ := h
  refine ⟨U, hU, ?_⟩
  filter_upwards [hu] with x hx
  by_cases ht : x.val 0 ≤ L i
  · filter_upwards [hx ht] with z hz
    exact (selection_iff hs i J L hL Slices he E C j hJ F hF x z).trans
      (hz.trans ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩)
  apply Filter.Eventually.of_forall
  intro z
  constructor
  · intro h
    exact (ht (((selection_iff hs i J L hL Slices he E C j hJ F hF x z).mp h).2.1)).elim
  exact fun h => (ht h.1).elim

set_option maxHeartbeats 3000000 in
-- Keep the inherited labels of the canonical positive source throughout the chart.
set_option maxRecDepth 6400 in
-- Both child chambers depend on the chosen length face.
theorem reduction (he : (N₀).toOriginal (A₀) hA₀ =
      (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm) :
    let K := fun c => (W₀).typeData _ _ (stable g i J hs c)
    ∃ (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
      (j : Fin 1 ↪ Fin (pantsDimension g nn)) (F : X₀ ≃ᵐ (Y₀))
      (ι : ∀ c : Fin 2, Deck (K c).reference.val →* Deck (R₀).val),
      CuspBounds.Labelled i J E j ∧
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
      (Fits hs i J L hL Slices F → CuspGluing.CellIntegral hs L k i J) := by
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨E, C, j, F, ι, hCut, hMeasure, hLength, hRep, hInt⟩ :=
    CuspMatch.reduction hs i J L hL Slices l
  have hJ : CuspBounds.Labelled i J E j := by
    change Nonempty ((CuspAdapted.diagram l (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism (D))
    rw [CuspAdapted.diagram_eq]
    exact hCut
  exact ⟨E, C, j, F, ι, hJ, hMeasure, hLength, hRep, fun h =>
    hInt (matches_of_fits hs i J L hL Slices he E C j hJ F hLength h)⟩

end WP.V5.GenuineChildCut.CuspValue
end
