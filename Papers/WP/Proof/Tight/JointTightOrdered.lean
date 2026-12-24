import Papers.WP.Proof.Tight.JointTightMarked
import Papers.WP.Proof.Tight.JointTightCutKernel

/-! The ordinary labelled graph retains the placement of every free
boundary. The parent and the cut curves must be tight simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightOrdered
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

def Pattern (D : MulticurveCutData (p + n) k) (w : Fin k → ReferenceUnorientedWord (R₀)) : Prop :=
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  markedOrderedDescriptor (S₀) (l₀) D (fun i => w i)

def admissible (w : Fin k → ReferenceUnorientedWord (R₀)) (q : X₀) : Prop :=
  TightCutKernel.test (Equiv.refl _) p q ∧ TightMarked.Static (P₀) w ∧
    ∀ i, TightMarked.Wins q (w i)

def weight (w : Fin k → ReferenceUnorientedWord (R₀)) (F : (Fin k → ℝ) → ℝ≥0∞) :
    X₀ → ℝ≥0∞ :=
  {q : X₀ | admissible hg w q}.indicator (fun q => F (fun i => TightWords.length q (w i)))

def count (D : MulticurveCutData (p + n) k) (F : (Fin k → ℝ) → ℝ≥0∞) (q : X₀) : ℝ≥0∞ :=
  ∑' w : {w // Pattern hg D w}, weight hg w.val F q

theorem measurable_weight (w : Fin k → ReferenceUnorientedWord (R₀)) (F : (Fin k → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (hm : MeasurableSet {q : X₀ | TightCutKernel.test (Equiv.refl _) p q}) :
    Measurable (weight hg w F (A := A)) := by
  have h : Measurable (fun q : X₀ => fun i => TightWords.length q (w i)) :=
    Measurable.of_eval fun i => TightWords.measurable_length (w i)
  apply (hF.comp h).indicator
  by_cases hs : TightMarked.Static (P₀) w
  · simp only [admissible, hs, true_and]
    rw [ofPred_and, ofPred_forall]
    exact hm.inter (MeasurableSet.iInter fun i => TightMarked.measurable_wins _)
  simp [admissible, hs]

theorem measurable_count (D : MulticurveCutData (p + n) k) (F : (Fin k → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (hm : MeasurableSet {q : X₀ | TightCutKernel.test (Equiv.refl _) p q}) :
    Measurable (count hg D F (A := A)) := by
  let _ : Countable (ReferenceUnorientedWord (R₀)) :=
    (show Surjective (referenceUnorientedWord (R := R₀)) from Quot.mk_surjective).countable
  exact Measurable.tsum fun w => measurable_weight hg w.val F hF hm

end WP.V5.GenuineChildCut.TightOrdered
end
