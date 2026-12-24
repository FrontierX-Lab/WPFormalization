import Papers.WP.Proof.Tight.JointTightDecomposition
import Papers.WP.Proof.Tight.JointTightExactSum
import Papers.WP.Proof.Tight.JointTightAssignedPhysical
import Papers.WP.Proof.Tight.JointTightAssignedZero

/-! Assemble the marked orbital integral from exact disintegration, with
the full symmetry and every assignment of free boundary labels retained.
The pointwise child test is isolated from the integral identity. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightIntegration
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

open TightGeometry TightTopology TightAssigned TightAssignedMass

variable {g p n k : ℕ}

theorem same {R : CofiniteSurfaceGroup} {m : ℕ} {P : PeripheralSystem R.val m}
    {M : GeometricMarkingGroup P} {A : Fin m → ℝ} (B : InversePrecompositionAction P A M)
    (H : Subgroup (MappingClass P M)) (t : MarkedClass P A → ℝ≥0∞)
    (hi : ∀ r : H, ∀ x, t (BorderedWP.move P _ B r.val x) = t x)
    (q w : MarkedClass P A) (he : forgetMarking P _ q = forgetMarking P _ w) :
    (∑' c : MappingClass P M ⧸ H, t (BorderedWP.move P _ B c.out⁻¹ q)) =
     ∑' c : MappingClass P M ⧸ H, t (BorderedWP.move P _ B c.out⁻¹ w) := by
  let _ := B.action
  obtain ⟨a, ha⟩ := (B.orbit_fibres w q).mp he.symm
  subst q
  exact TightMark.shift H t hi a w

section Fixed
variable (hg : Stable g (p + n)) (D : MulticurveCutData p k)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (a : Fin n → Fin D.components)
    (L : Fin p → ℝ) (K : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (hK : ∀ i, 0 ≤ K i)

local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2
local notation "A₀" => Fin.append L K
local notation "hA₀" => append_nonneg L K hL hK
local notation "π₀" => forgetMarking (P₀) (A₀)

def Fits : Prop :=
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  TightAssignedPhysical.Matches hg D a hs L K (l₀)

def observable (F : (Fin k → ℝ) → ℝ≥0∞) (X : actualWPModuli g (p + n) (A₀)) : ℝ≥0∞ :=
  TightOrdered.count hg (extend D a) F (marking g (p + n) (A₀) X)

include hL hK in
theorem measurable (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (observable hg D a L K F) :=
  (TightOrdered.measurable_count hg _ F hF TightAssignedParent.measurable_test).comp
    (exists_marking g (p + n) hg (A₀) (hA₀)).choose_spec.1

set_option maxHeartbeats 4000000 in
-- The marked section and the cut chart use representatives of the same WP surface.
set_option maxRecDepth 6800 in
-- All boundary indices are kept through the coset comparison.
include hs hL hK in
theorem term (i₀ : Fin k) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c) + k + 1 = g + D.components)
    (hMatch : Fits hg D hs a L K) (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, observable hg D a L K F X ∂actualWPModuliMeasure g (p + n) (A₀)) =
      ((extend D a).orientationStabilizerIndex : ℝ≥0∞)⁻¹ * contribution D a L K F := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨S, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  obtain ⟨E, C, j, hD, h⟩ := TightAssignedPhysical.integral hg S D a hs L K hL hK
    (fun g n st A hA => (hS g n st A hA).2) i₀ hc he (l₀) hMatch
  refine h F hF _ (measurable hg D a L K hL hK F hF) ?_
  intro w
  let X := (actualWPStableModuliEquiv g (p + n) (A₀) hg (hA₀)).symm ((π₀) w)
  let q := marking g (p + n) (A₀) X
  have e : (π₀) q = (π₀) w :=
    ((exists_marking g (p + n) hg (A₀) (hA₀)).choose_spec.2 X).trans
      ((actualWPStableModuliEquiv g (p + n) (A₀) hg (hA₀)).apply_symm_apply _)
  let B := (S.typeSource g (p + n) hg).family.action (A₀) (hA₀)
  refine (TightExactSum.hCount hg S L K (hA₀) E C j (extend D a) hD F q).trans ?_
  exact same B (referenceOrderedTupleStabilizer (S₀).markingGroup (fun i => (E.axis (j i)).deck))
    (TightAssignedParent.weight C j F) (TightAssignedParent.invariant C j B F) q w e

end Fixed

def Matching : Prop :=
  ∀ {g p n k : ℕ} (o : topology.Orbit g p k), Stable g p → 0 < k →
    ∀ (hg : Stable g (p + n)) (L : Fin p → ℝ) (K : Fin n → ℝ),
      (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ K i) →
      ∀ a : Fin n → Fin (topology.cut o).components,
        Fits hg (topology.cut o) (topology.cut_stable o) a L K

set_option maxHeartbeats 3000000 in
-- Distribute the finite assignment sum and cancel each whole matching multiplicity.
theorem integral (h : Matching) (o : topology.Orbit g p k) (hs : Stable g p)
    (L : Fin p → ℝ) (K : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (hK : ∀ i, 0 ≤ K i)
    (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X in jointTightRegions.region g p n L K, topology.orbitSum o F X
      ∂jointGeometry.wpMeasure g (p + n) (Fin.append L K)) =
      ((topology.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
          F x * ENNReal.ofReal ((topology.cut o).tightCutKernel jointTightRegions L K x) *
          ∏ i, ENNReal.ofReal (x i) := by
  by_cases hk : k = 0
  · subst k
    exact TightAssignedZero.integral o hs L K hL hK F
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  let D := topology.cut o
  let st := topology.cut_stable o
  let hg : Stable g (p + n) := by unfold Stable at hs ⊢; omega
  let μ := actualWPModuliMeasure g (p + n) (Fin.append L K)
  let U := jointTightRegions.region g p n L K
  let f : actualWPModuli g (p + n) (Fin.append L K) → ℝ≥0∞ :=
    U.indicator (topology.orbitSum o F)
  let J (a : Fin n → Fin D.components) := ((extend D a).orientationStabilizerIndex : ℝ≥0∞)
  have hm : Measurable f := (TightMarked.measurable o L K F hF).indicator
    (jointTightRegions.measurable_region g p n L K)
  have ma (a : Fin n → Fin D.components) :
      Measurable (fun X => J a * observable hg D a L K F X) :=
    measurable_const.mul (measurable hg D a L K hL hK F hF)
  have he (X) : (D.orientationStabilizerIndex : ℝ≥0∞) * f X =
      ∑ a : Fin n → Fin D.components, J a * observable hg D a L K F X :=
    TightDecomposition.orbit hg o F X
  have hU : MeasurableSet (jointTightRegions.region g p n L K) :=
    jointTightRegions.measurable_region g p n L K
  rw [← sum_contribution D L K st F hF, ← lintegral_indicator hU]
  change (∫⁻ X, f X ∂μ) = (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ * _
  have hn : (D.orientationStabilizerIndex : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast D.orientationStabilizerIndex_pos.ne'
  have hi : (∫⁻ X, f X ∂μ) = (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
      ((D.orientationStabilizerIndex : ℝ≥0∞) * ∫⁻ X, f X ∂μ) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
  refine hi.trans (congrArg ((D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ * ·) ?_)
  rw [← lintegral_const_mul _ hm]
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun a _ => ma a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_const_mul _ (measurable hg D a L K hL hK F hF),
    term hg D st a L K hL hK i₀ (topology.cut_connected o) (topology.cut_euler o)
      (h o hs (Nat.pos_of_ne_zero hk) hg L K hL hK a) F hF, ← mul_assoc]
  have hj : J a ≠ 0 := by
    unfold J
    exact_mod_cast (extend D a).orientationStabilizerIndex_pos.ne'
  change J a * (J a)⁻¹ * _ = _
  rw [ENNReal.mul_inv_cancel hj (ENNReal.natCast_ne_top _), one_mul]

local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

def integration (h : Matching) :
    BuddLionsTightIntegration jointGeometry jointTightRegions (H₀) geodesics topology where
  coefficient o := ((topology.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹
  coefficient_pos o := TightCutKernel.coefficient_pos (topology.cut o)
  coefficient_le_one o := TightCutKernel.coefficient_le_one (topology.cut o)
  coefficient_connected o := TightCutKernel.coefficient_eq_of_one (topology.cut o)
  orbitSum_measurable := TightMarked.measurable
  cutKernel_measurable o := TightCutKernel.measurable _ (topology.cut_stable o)
  orbit_integral := integral h

end WP.V5.GenuineChildCut.TightIntegration
end
