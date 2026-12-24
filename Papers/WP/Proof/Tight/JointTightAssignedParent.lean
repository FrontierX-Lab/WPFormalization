import Papers.WP.Proof.Tight.JointTightMotion
import Papers.WP.Proof.Tight.JointTightCutKernel

/-! Exact orbit weights on the protected parent, including the full
positive-length test among all words in each filled class. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedParent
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

variable {g p n k : ℕ}

section Parent
variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val (p + n)}
  {A : Fin (p + n) → ℝ} {E : ReferencePants R P g}
  (C : MeasurablePhysicalFNCoordinates E A) (j : Fin k ↪ Fin (pantsDimension g (p + n)))

local notation "X" => MarkedClass P A
local notation "axis" => E.axis ∘ j

def accepts (u : Fin k → PSLAxis R.val) (q : X) : Prop :=
  TightCutKernel.test (Equiv.refl _) p q ∧
    TightMarked.Static P (fun i => referenceUnorientedWord (u i).deck) ∧
    ∀ i, TightMarked.Wins q (referenceUnorientedWord (u i).deck)

theorem measurable_test : MeasurableSet {q : X | TightCutKernel.test (Equiv.refl _) p q} := by
  classical
  change MeasurableSet {q : X | ∀ i : Fin (p + n), i.val < p → ∀ c : Cycle P,
    CuspDefect.projection P p c.val = CuspDefect.projection P p (boundary P i).val →
      cycleLength q c ≤ A i → c = boundary P i}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i.val < p
  · simp only [hi, true_implies]
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun c => ?_
    by_cases h : CuspDefect.projection P p c.val = CuspDefect.projection P p (boundary P i).val
    · by_cases he : c = boundary P i
      · simp [he]
      · simp only [h, he, true_implies, imp_false, not_le]
        exact measurableSet_lt measurable_const (measurable_cycleLength c)
    · simp [h]
  · simp [hi]

theorem measurable_accepts (u : Fin k → PSLAxis R.val) :
    MeasurableSet {q : X | accepts u q} := by
  classical
  refine measurable_test.inter ?_
  change MeasurableSet {q : X | TightMarked.Static P (fun i => referenceUnorientedWord (u i).deck) ∧
    ∀ i, TightMarked.Wins q (referenceUnorientedWord (u i).deck)}
  by_cases h : TightMarked.Static P (fun i => referenceUnorientedWord (u i).deck)
  · simp only [h, true_and]
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => TightMarked.measurable_wins _
  · simp [h]

def radii (q : X) : Fin k → ℝ := fun i => (C.chart q).val.1 (j i)

def weight (F : (Fin k → ℝ) → ℝ≥0∞) : X → ℝ≥0∞ :=
  {q : X | accepts (axis) q}.indicator (fun q => F (radii C j q))

theorem measurable_weight (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (weight C j F) := by
  have hm : Measurable (radii C j) := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (j i)).comp
      (measurable_fst.comp (measurable_subtype_coe.comp C.chart.measurable))
  exact (hF.comp hm).indicator (measurable_accepts _)

theorem marking (u : Fin k → PSLAxis R.val) (a : PeripheralRelabelling P 1)
    (ha : ∀ i, pslConjugateOrInverse (u i).deck (a.deck (u i).deck))
    (ρ : MarkedRepresentation P A) :
    accepts u (toMarkedClass (a.move P A ρ)) ↔ accepts u (toMarkedClass ρ) := by
  unfold accepts
  have he (i) : CuspTransfer.send a.deck.toMonoidHom (referenceUnorientedWord (u i).deck) =
      referenceUnorientedWord (u i).deck :=
    Quot.sound (pslConjugateOrInverse_equivalence.symm (ha i))
  rw [TightCutKernel.relabel a (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) p ρ]
  simp_rw [TightMotion.wins, he]

variable {M : GeometricMarkingGroup P} (B : InversePrecompositionAction P A M)

include B in
theorem invariant (F : (Fin k → ℝ) → ℝ≥0∞) (r : referenceOrderedTupleStabilizer M
    (fun i => (E.axis (j i)).deck)) (q : X) :
    weight C j F (BorderedWP.move P _ B r.val q) = weight C j F q := by
  let _ := M.inner_normal
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective r.val⁻¹
  have hm : mappingClassOf P M f = r.val⁻¹ := hf
  have hi : mappingClassOf P M f⁻¹ = r.val := by rw [map_inv, hm, inv_inv]
  have hs := (markingClassOf_mem_referenceOrderedTupleStabilizer M
    (fun i => (E.axis (j i)).deck) f).mp
    (hm.symm ▸ (referenceOrderedTupleStabilizer M
      (fun i => (E.axis (j i)).deck)).inv_mem r.property)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hx : toMarkedClass ρ = q := hρ
  have hl : radii C j (BorderedWP.move P _ B r.val q) = radii C j q := by
    funext i
    rw [← hi, ← hx, BorderedWP.move, B.on_representatives, radii, radii,
      C.actualLength, C.actualLength]
    exact markedPhysicalLength_eq_of_signed_conjugate ρ.val (hs i)
  have ha := (M.geometric_mem f.val).mp f.property
  obtain ⟨T, hT, hE⟩ := ha.2
  let a : PeripheralRelabelling P 1 :=
    { deck := f.val
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := T
      lift_isotopy := hT
      lift_equivariant := hE }
  let U := {q : X | accepts (axis) q}
  have hw : BorderedWP.move P _ B r.val q ∈ U ↔ q ∈ U := by
    rw [← hi, ← hx, BorderedWP.move, B.on_representatives]
    exact marking (axis) a hs ρ
  by_cases h : q ∈ U
  · rw [weight, indicator_of_mem (hw.mpr h), indicator_of_mem h, hl]
  · rw [weight, indicator_of_notMem (mt hw.mp h), indicator_of_notMem h]

end Parent

variable (hg : Stable g (p + n)) (Slices : ClassicalBorderedSlices W₀)
    (L : Fin p → ℝ) (K : Fin n → ℝ) (hA : ∀ i, 0 ≤ Fin.append L K i)

local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g (p + n) hg
local notation "A₀" => Fin.append L K
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) hA

def count (E : ReferencePants (R₀) (P₀) g)
    (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin k ↪ Fin (pantsDimension g (p + n))) (F : (Fin k → ℝ) → ℝ≥0∞) (q : X₀) : ℝ≥0∞ :=
  let H := referenceOrderedTupleStabilizer (M₀) (fun i => (E.axis (j i)).deck)
  ∑' c : MappingClass (P₀) (M₀) ⧸ H,
    weight C j F (BorderedWP.move (P₀) _ (B₀) c.out⁻¹ q)

end WP.V5.GenuineChildCut.TightAssignedParent
end
