import Papers.WP.Proof.Tight.JointTightRawIntegral
import Papers.WP.Proof.Tight.JointTightUnfold
import Papers.WP.Proof.Tight.JointTightParent

/-! Physical integral domination for every ordinary labelled cut that
stays stable after filling. The only property of the observable used is
domination by the stabilizer cosets carrying minimal cut words. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightPhysical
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g n k : ℕ} (hg : Stable g n) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData n k) (hs : ∀ c, Stable (D.genus c) (degree D c))

local notation "S₀" => (W₀).typeData g n hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hg
local notation "A₀" => fun _ : Fin n => (0 : ℝ)
local notation "hA₀" => (fun _ : Fin n => (le_refl (0 : ℝ)))
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "K₀" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

def count (E : ReferencePants (R₀) (P₀) g)
    (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin k ↪ Fin (pantsDimension g n)) (L : ℝ) (p : X₀) : ℝ≥0∞ :=
  let H := referenceOrderedTupleStabilizer (M₀) (fun i => (E.axis (j i)).deck)
  ∑' c : MappingClass (P₀) (M₀) ⧸ H,
    TightParent.weight C j L (BorderedWP.move (P₀) _ (B₀) c.out⁻¹ p)

include hs in
lemma contribution (L : ℝ) :
    (∫⁻ x : PositiveLengths k, (∫⁻ y, TightChildPieces.test D x L y
      ∂Measure.pi (TightChildPieces.measure D x)) *
      ∏ i, ENNReal.ofReal (x.val i) ∂positiveLengthMeasure) ≤
        TightRawIntegral.contribution D L := by
  let U := {x : Fin k → ℝ | ∀ i, 0 < x i}
  have hU : MeasurableSet U := by
    unfold U
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  let T := fun x => cutLengthTest k L x * ENNReal.ofReal (TightLabelledCuts.childMass D x) *
    ∏ i, ENNReal.ofReal (x i)
  calc
    _ = ∫⁻ x : Fin k → ℝ in U, T x := by
      rw [← lintegral_subtype_comap hU]
      apply lintegral_congr
      intro x
      rw [TightChildPieces.integral D x hs]
    _ ≤ _ := lintegral_mono_set (fun _ h i => (h i).le)

set_option maxHeartbeats 6000000 in
-- The same reference marking occurs simultaneously on the mother and all child charts.
set_option maxRecDepth 6800 in
-- Cusp labels are dependent on the vertices of the chosen incidence graph.
include hs in
theorem bound (hS : ∀ g n (st : Stable g n) A hA, (Slices.typeSource g n st).toOriginal A hA =
    (actualWPStableModuliEquiv g n A st hA).symm)
    (i₀ : Fin k) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c) + k + 1 = g + D.components)
    (l : SL2Lift (Deck (R₀).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ∃ (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
      (j : Fin k ↪ Fin (pantsDimension g n)),
      Nonempty ((CuspAdapted.diagram l (P₀) (E.axis ∘ j)
        (CuspAdapted.simple E j)).Isomorphism D) ∧
      ∀ (L : ℝ) (u : actualWPModuli g n (A₀) → ℝ≥0∞), Measurable u →
        (∀ p : X₀, u ((actualWPStableModuliEquiv g n (A₀) hg (hA₀)).symm ((π₀) p)) ≤
          count hg Slices E C j L p) →
        (∫⁻ X, u X ∂actualWPModuliMeasure g n (A₀)) ≤ TightRawIntegral.contribution D L := by
  let b : LengthFace n {r | (A₀) r = 0} :=
    ⟨(A₀), fun _ => ⟨fun h => h, fun h => (h rfl).elim⟩⟩
  obtain ⟨E, C, j, F, ι, hSide, hCut, hMeasure, hLength, hRep, hInt⟩ :=
    TightUnfold.disintegration W₀ Slices D (TightChildPieces.stable D hs) hg i₀ hc he l b
  refine ⟨E, C, j, ?_, ?_⟩
  · rw [CuspAdapted.diagram_eq]
    exact hCut
  intro L u hu hcount
  let e := (N₀).toOriginal (A₀) (hA₀)
  have hν := ((N₀).measure_preserving (A₀) (hA₀)).lintegral_comp hu
  change (∫⁻ z, (u ∘ e) z ∂(ν₀)) = ∫⁻ X, u X ∂actualWPModuliMeasure g n (A₀) at hν
  rw [← hν]
  refine le_trans ?_ (contribution D hs L)
  refine hInt (TightParent.weight C j L) (TightParent.measurable_weight C j L)
    (TightParent.invariant C j (B₀) L) (u ∘ e) ?_
    (fun x => TightChildPieces.test D x L) (fun x => measurable_test D x hs L)
    (nonnegative D) ?_
  · filter_upwards with z
    intro p hp
    rw [← hp]
    change u ((N₀).toOriginal (A₀) (hA₀) ((π₀) p)) ≤ _
    rw [hS]
    exact hcount p
  filter_upwards with x
  filter_upwards with z
  let q := F.symm (x, z)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hq : toMarkedClass ρ = q := hρ
  have hρ' : F (toMarkedClass ρ) = (x, z) := F.eq_symm_apply.mp hq
  have hr : TightParent.radii C j q = x.val := by
    funext i
    have h := hLength (F.symm (x, z)) i
    rw [F.apply_symm_apply] at h
    exact h.symm
  let y := fun c => (Slices.typeSource _ _ (TightChildPieces.stable D hs c)).originalChildQuotient
    (TightChildPieces.inherited D x c) (nonnegative D x c)
    (((Slices.typeSource _ _ (TightChildPieces.stable D hs c)).family.coordinates _
        (nonnegative D x c)).chart.symm
      (z.2 c))
  change TightParent.weight C j L q ≤ TightChildPieces.test D x L y
  let U := {p | TightParent.Wins (P₀) (E.axis ∘ j) (TightParent.radii C j p) p}
  by_cases h : q ∈ U
  · have hw : TightParent.Wins (P₀) (E.axis ∘ j) x.val (toMarkedClass ρ) := by
      rw [hq, ← hr]
      exact h
    have hy : y ∈ Set.pi univ (pieces D x) := by
      intro c _
      have hh := hRep ρ c
      dsimp only at hh
      rw [hρ'] at hh
      obtain ⟨_, τ, hτ, hχ⟩ := hh
      let T := Slices.typeSource _ _ (TightChildPieces.stable D hs c)
      have h' : (T.family.coordinates _ (nonnegative D x c)).chart.symm (z.2 c) =
          toMarkedClass τ := (T.family.coordinates _ _).chart.symm_apply_eq.mpr hχ.symm
      change T.originalChildQuotient _ _ _ ∈ pieces D x c
      rw [h']
      change (Slices.typeSource _ _ (TightChildPieces.stable D hs c)).toOriginal
        (TightChildPieces.inherited D x c)
        (nonnegative D x c) (toModuli τ) ∈
          CuspMask.region (TightChildPieces.inherited D x c) (order D c) (degree D c)
      rw [hS]
      exact (CuspMask.read (TightChildPieces.stable D hs c) _ (nonnegative D x c) (order D c)
        (degree D c)
        (toMarkedClass τ)).mpr
          (TightParent.test D (E.axis ∘ j) c (Q₀ c) (ι c) (hSide c) x ρ hw τ hτ
            (hs c) (K₀ c).pants)
    rw [TightParent.weight, indicator_of_mem h, TightChildPieces.test, indicator_of_mem hy, hr]
  rw [TightParent.weight, indicator_of_notMem h]
  exact zero_le

end WP.V5.GenuineChildCut.TightPhysical
end
