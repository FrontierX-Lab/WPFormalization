import Papers.WP.Proof.Tight.JointTightOrdered
import Papers.WP.Proof.Tight.JointTightWeights

/-! Each marked word tuple contributes once for each actual isomorphism
to the base cut. Restoring the free labels gives a disjoint partition of
these isomorphisms with the precise stabilizer factors. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightDecomposition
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

open TightGeometry TightTopology TightWords
open scoped _root_.Classical

variable {g p n k : ℕ}

variable (hg : Stable g (p + n)) {A : Fin (p + n) → ℝ}
local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2
local notation "X₀" => MarkedClass (P₀) A

open TightDescriptor TightAssigned TightFilledStable TightOrdered

set_option maxHeartbeats 1600000 in
-- Ordered words determine their full cut even before any labels are filled.
theorem pattern_iff (w : Fin k → ReferenceUnorientedWord (R₀))
    (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u)
    (hw : ∀ i, referenceUnorientedWord (u i).deck = w i) (D : MulticurveCutData (p + n) k) :
    Pattern hg D w ↔ Nonempty ((diagram hg u hu).Isomorphism D) := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  constructor
  · rintro ⟨v, hv, hz, ⟨I⟩⟩
    have hh : (fun i => referenceWordClass (v i).deck) ∈
        MulAction.orbit (MappingClass (P₀) (S₀).markingGroup)
          (fun i => referenceWordClass (u i).deck) := by
      refine ⟨1, (one_smul (MappingClass (P₀) (S₀).markingGroup) _).trans ?_⟩
      funext i
      exact (hw i).trans (hz i).symm
    obtain ⟨J⟩ := original_native_cut_isomorphism_of_reference_orbit (S₀) (l₀) u v hu hv hh
    exact ⟨J.trans I⟩
  exact fun h => ⟨u, hu, hw, h⟩

theorem split (D : MulticurveCutData p k) (hc : D.ConnectedWithin Finset.univ)
    (w : Fin k → ReferenceUnorientedWord (R₀)) (v : ℝ≥0∞) :
    (D.orientationStabilizerIndex : ℝ≥0∞) * (if HasCut hg w D then v else 0) =
      ∑ a : Fin n → Fin D.components,
        ((extend D a).orientationStabilizerIndex : ℝ≥0∞) *
          if Pattern hg (extend D a) w then v else 0 := by
  by_cases h : HasCut hg w D
  · rw [ite_eq_left h]
    obtain ⟨u, hu, hw, hI⟩ := h
    have he := TightWeights.mass D (diagram hg u hu) hc v
    rw [ite_eq_left hI] at he
    refine he.trans (Finset.sum_congr rfl ?_)
    intro a _
    simp only [pattern_iff hg w u hu hw]
  rw [ite_eq_right h, mul_zero]
  symm
  refine Finset.sum_eq_zero fun a _ => ?_
  have hn : ¬Pattern hg (extend D a) w := by
    rintro ⟨u, hu, hw, ⟨J⟩⟩
    apply h
    exact ⟨u, hu, hw, ⟨TightWeights.project D (diagram hg u hu) a J⟩⟩
  rw [ite_eq_right hn, mul_zero]

theorem sum (D : MulticurveCutData p k) (hc : D.ConnectedWithin Finset.univ)
    (F : (Fin k → ℝ) → ℝ≥0∞) (q : X₀) :
    (D.orientationStabilizerIndex : ℝ≥0∞) *
        (∑' w, if HasCut hg w D then TightOrdered.weight hg w F q else 0) =
      ∑ a : Fin n → Fin D.components,
        ((extend D a).orientationStabilizerIndex : ℝ≥0∞) * count hg (extend D a) F q := by
  have he (a : Fin n → Fin D.components) :
      count hg (extend D a) F q = ∑' w,
        if Pattern hg (extend D a) w then TightOrdered.weight hg w F q else 0 := by
    refine (tsum_subtype {w | Pattern hg (extend D a) w}
      (fun w => TightOrdered.weight hg w F q)).trans ?_
    refine tsum_congr fun w => ?_
    by_cases h : Pattern hg (extend D a) w
    · rw [ite_eq_left h, indicator_of_mem]
      exact h
    rw [ite_eq_right h, indicator_of_notMem]
    exact h
  simp_rw [he, ← ENNReal.tsum_mul_left]
  rw [← tsum_fintype (L := .unconditional _), ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_fintype]
  exact split hg D hc w _

set_option maxHeartbeats 2000000 in
-- Read both the parent test and the occupied orbit on the same marked slice.
theorem orbit {L : Fin p → ℝ} {K : Fin n → ℝ} (o : topology.Orbit g p k)
    (F : (Fin k → ℝ) → ℝ≥0∞) (X : TightSurface jointGeometry g p n L K) :
    let D := topology.cut o
    (D.orientationStabilizerIndex : ℝ≥0∞) *
        (jointTightRegions.region g p n L K).indicator (topology.orbitSum o F) X =
      ∑ a : Fin n → Fin D.components, ((extend D a).orientationStabilizerIndex : ℝ≥0∞) *
        count hg (extend D a) F (marking g (p + n) (Fin.append L K) X) := by
  let q := marking g (p + n) (Fin.append L K) X
  let D := topology.cut o
  dsimp only
  rw [← sum hg _ (topology.cut_connected o), TightCutKernel.region_eq]
  congr 1
  by_cases h : TightCutKernel.test (Equiv.refl _) p q
  · rw [indicator_of_mem, TightMarked.orbit hg]
    · refine tsum_congr fun w => ?_
      by_cases hD : HasCut hg w D
      · rw [ite_eq_left hD]
        by_cases ha : admissible hg w q
        · rw [TightOrdered.weight, indicator_of_mem, indicator_of_mem]
          · exact ha
          exact ⟨⟨ha.2.1, hD⟩, ha.2.2⟩
        rw [TightOrdered.weight, indicator_of_notMem, indicator_of_notMem]
        · exact ha
        exact fun hu => ha ⟨h, hu.1.1, hu.2⟩
      rw [ite_eq_right hD, indicator_of_notMem]
      exact fun hu => hD hu.1.2
    exact h
  rw [indicator_of_notMem]
  · symm
    apply ENNReal.tsum_eq_zero.mpr
    intro w
    rw [TightOrdered.weight, indicator_of_notMem, ite_self]
    exact fun hu => h hu.1
  exact h

end WP.V5.GenuineChildCut.TightDecomposition
end
