import Papers.WP.Proof.Tight.JointTightAssignedMass
import Papers.WP.Proof.Tight.JointTightAssignedParent
import Papers.WP.Proof.Tight.JointTightAssignedLinked

/-! The exact WP integral for one assignment, reduced to the geometric
matching statement on the actual marked chambers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedPhysical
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
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open TightAssigned TightAssignedMass TightAssignedParent

variable {g n p k : ℕ} (hg : Stable g (p + n)) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (L : Fin p → ℝ) (K : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (hK : ∀ i, 0 ≤ K i)

local notation "D₀" => extend D a
local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g (p + n) hg
local notation "A₀" => Fin.append L K
local notation "hA₀" => TightAssignedMass.append_nonneg L K hL hK
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "st₀" => fun c => TightAssigned.stable D a c hs
local notation "K₀" c:max => (W₀).typeData _ _ (TightAssigned.stable D a c hs)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

def Matches (l : SL2Lift (Deck (R₀).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    Prop :=
  ∀ (E : ReferencePants (R₀) (P₀) g) (j : Fin k ↪ Fin (pantsDimension g (p + n)))
    (ι : ∀ c : Fin D.components, Deck (K₀ c).reference.val →* Deck (R₀).val),
    (let T := actualReferencePantsCut (R₀) l (P₀) E
     CuspChamber.Identified W₀ (R₀) l (P₀) T.classes T.injective T.simple T.disjoint
       (actual_reference_native_finite_area (R₀) l) j (D₀) (st₀) ι) →
    (∀ c, CuspTag.Side (P₀) (E.axis ∘ j) (D₀) c (Q₀ c) (ι c)) →
    ∀ (x : PositiveLengths k) (ρ : MarkedRepresentation (P₀) (A₀)),
      (∀ i, physicalLength (ρ.val.hom (E.axis (j i)).deck) = x.val i) →
      ∀ τ : ∀ c : Fin D.components, MarkedRepresentation (Q₀ c) (inherited D a L K x c),
        (∀ c, (τ c).val = restrictMarkedHolonomy (ι c) ρ.val) →
        (accepts (E.axis ∘ j) (toMarkedClass ρ) ↔
          ∀ c, TightCutKernel.test (order D a c) (D.boundaryCount c) (toMarkedClass (τ c)))

set_option maxHeartbeats 6000000 in
-- Resolve the shared parent and child WP types along the inherited boundary order.
set_option maxRecDepth 6800 in
-- The quotient maps carry the full marking and geometric reference data.
include hs hL hK in
theorem integral (hS : ∀ g n (st : Stable g n) A hA, (Slices.typeSource g n st).toOriginal A hA =
    (actualWPStableModuliEquiv g n A st hA).symm)
    (i₀ : Fin k) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑ c, D.genus c) + k + 1 = g + D.components)
    (l : SL2Lift (Deck (R₀).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hMatch : Matches hg D a hs L K l) :
    ∃ (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
      (j : Fin k ↪ Fin (pantsDimension g (p + n))),
      Nonempty ((CuspAdapted.diagram l (P₀) (E.axis ∘ j)
        (CuspAdapted.simple E j)).Isomorphism (D₀)) ∧
      ∀ (F : (Fin k → ℝ) → ℝ≥0∞), Measurable F →
      ∀ (u : actualWPModuli g (p + n) (A₀) → ℝ≥0∞), Measurable u →
        (∀ q : X₀, u ((actualWPStableModuliEquiv g (p + n) (A₀) hg (hA₀)).symm ((π₀) q)) =
          count hg Slices L K (hA₀) E C j F q) →
        (∫⁻ X, u X ∂actualWPModuliMeasure g (p + n) (A₀)) =
          ((D₀).orientationStabilizerIndex : ℝ≥0∞)⁻¹ * contribution D a L K F := by
  have hA : ∀ i, 0 ≤ (A₀) i := hA₀
  let b : LengthFace (p + n) {r | (A₀) r = 0} :=
    ⟨(A₀), fun i => ⟨fun h => h, fun h => lt_of_le_of_ne (hA i) (Ne.symm h)⟩⟩
  obtain ⟨E, C, j, Φ, ι, hCh, hSide, hCut, hMeasure, hLength, hRep, hInt⟩ :=
    TightAssignedLinked.disintegration W₀ Slices (D₀) (st₀) hg i₀ hc he l b
  refine ⟨E, C, j, ?_, ?_⟩
  · rw [CuspAdapted.diagram_eq]
    exact hCut
  intro F hF u hu hcount
  let e := (N₀).toOriginal (A₀) (hA₀)
  have hν := ((N₀).measure_preserving (A₀) (hA₀)).lintegral_comp hu
  change (∫⁻ z, (u ∘ e) z ∂(ν₀)) = ∫⁻ X, u X ∂actualWPModuliMeasure g (p + n) (A₀) at hν
  rw [← hν, ← positive_integral D a L K hs hL hK F]
  refine hInt (TightAssignedParent.weight C j F) (measurable_weight C j F hF)
    (invariant C j (B₀) F) (u ∘ e) ?_
    (fun x => TightAssignedMass.test D a L K x F)
    (fun x => TightAssignedMass.measurable_test D a L K hs hL hK x F)
    (nonnegative D a L K hL hK) ?_
  · filter_upwards with z
    intro q hq
    rw [← hq]
    symm
    change u ((N₀).toOriginal (A₀) (hA₀) ((π₀) q)) = _
    rw [hS]
    exact hcount q
  filter_upwards with x
  filter_upwards with z
  let q := Φ.symm (x, z)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hq : toMarkedClass ρ = q := hρ
  have hρ' : Φ (toMarkedClass ρ) = (x, z) := Φ.eq_symm_apply.mp hq
  have hr : radii C j q = x.val := by
    funext i
    have h := hLength (Φ.symm (x, z)) i
    rw [Φ.apply_symm_apply] at h
    exact h.symm
  have hr' (i) : physicalLength (ρ.val.hom (E.axis (j i)).deck) = x.val i := by
    rw [← hr, ← hq]
    exact (C.actualLength ρ (j i)).symm
  let y := fun c => (Slices.typeSource _ _ (TightAssigned.stable D a c hs)).originalChildQuotient
    (inherited D a L K x c) (nonnegative D a L K hL hK x c)
    (((Slices.typeSource _ _ (TightAssigned.stable D a c hs)).family.coordinates _
        (nonnegative D a L K hL hK x c)).chart.symm (z.2 c))
  have ht (c : Fin D.components) :
      ∃ τ : MarkedRepresentation (Q₀ c) (inherited D a L K x c),
        τ.val = restrictMarkedHolonomy (ι c) ρ.val ∧
        (y c ∈ pieces D a L K x c ↔
          TightCutKernel.test (order D a c) (D.boundaryCount c) (toMarkedClass τ)) := by
    have hh := hRep ρ c
    dsimp only at hh
    rw [hρ'] at hh
    obtain ⟨_, τ, hτ, hχ⟩ := hh
    refine ⟨τ,hτ,?_⟩
    let T := Slices.typeSource _ _ (TightAssigned.stable D a c hs)
    have h' : (T.family.coordinates _ (nonnegative D a L K hL hK x c)).chart.symm (z.2 c) =
        toMarkedClass τ := (T.family.coordinates _ _).chart.symm_apply_eq.mpr hχ.symm
    change T.originalChildQuotient _ _ _ ∈ pieces D a L K x c ↔ _
    rw [h']
    change (Slices.typeSource _ _ (TightAssigned.stable D a c hs)).toOriginal
      (inherited D a L K x c) (nonnegative D a L K hL hK x c) (toModuli τ) ∈
        TightCutKernel.region (inherited D a L K x c) (order D a c) (D.boundaryCount c) ↔ _
    rw [hS]
    exact TightCutKernel.read (TightAssigned.stable D a c hs) _
      (nonnegative D a L K hL hK x c) (order D a c) (D.boundaryCount c) (toMarkedClass τ)
  choose τ hτ hfit using ht
  have heq : q ∈ {q : X₀ | accepts (E.axis ∘ j) q} ↔
      y ∈ Set.pi univ (pieces D a L K x) := by
    change accepts (E.axis ∘ j) q ↔ _
    rw [← hq, hMatch E j ι hCh hSide x ρ hr' τ hτ]
    exact ⟨fun h c _ => (hfit c).mpr (h c), fun h c => (hfit c).mp (h c (mem_univ c))⟩
  change TightAssignedParent.weight C j F q = TightAssignedMass.test D a L K x F y
  by_cases h : q ∈ {q : X₀ | accepts (E.axis ∘ j) q}
  · rw [TightAssignedParent.weight, indicator_of_mem h, TightAssignedMass.test,
      indicator_of_mem (heq.mp h), hr]
  · rw [TightAssignedParent.weight, indicator_of_notMem h, TightAssignedMass.test,
      indicator_of_notMem (mt heq.mpr h)]

end WP.V5.GenuineChildCut.TightAssignedPhysical
end
