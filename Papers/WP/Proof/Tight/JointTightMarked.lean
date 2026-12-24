import Papers.WP.Proof.Tight.JointTightTopology

/-! Countable static labels for the tight ordered orbit on each length face.
Every strictly positive word in the same filled class is a competitor,
including all nonsimple labels and all powers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMarked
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

section Labels
variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val (p + n))
    {A : Fin (p + n) → ℝ}
local notation "cap₀" => cappedWord (p := p) (k := n) P

def Static (w : Fin k → ReferenceUnorientedWord R) : Prop :=
  Injective w ∧
  (∀ i, Primitive (w i) ∧ Simple P (w i) ∧
    (cap₀) (w i) ≠ (cap₀) (referenceUnorientedWord 1) ∧
    ∀ b : Fin p, (cap₀) (w i) ≠ (cap₀) (boundary P (b.castAdd n)).val) ∧
  ∀ i j, i ≠ j → Apart P (w i) (w j)

variable {P}

def Wins (q : MarkedClass P A) (w : ReferenceUnorientedWord R) : Prop :=
  0 < TightWords.length q w ∧
    ∀ v : ReferenceUnorientedWord R, (cap₀) v = (cap₀) w →
      0 < TightWords.length q v → TightWords.length q v ≤ TightWords.length q w → v = w

theorem measurable_wins (w : ReferenceUnorientedWord R) :
    MeasurableSet {q : MarkedClass P A | Wins q w} := by
  let _ : Countable (ReferenceUnorientedWord R) :=
    (show Surjective (referenceUnorientedWord (R := R)) from Quot.mk_surjective).countable
  unfold Wins
  refine (measurableSet_lt measurable_const (TightWords.measurable_length w)).inter ?_
  change MeasurableSet {q : MarkedClass P A | ∀ v : ReferenceUnorientedWord R,
    (cap₀) v = (cap₀) w → 0 < TightWords.length q v →
      TightWords.length q v ≤ TightWords.length q w → v = w}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun v => ?_
  by_cases he : v = w
  · simp [he]
  by_cases h : (cap₀) v = (cap₀) w
  · simp only [h, true_implies, he, imp_false, not_le]
    simp only [imp_iff_not_or, not_lt]
    exact (measurableSet_le (TightWords.measurable_length v) measurable_const).union
      (measurableSet_lt (TightWords.measurable_length w) (TightWords.measurable_length v))
  · simp [h]

end Labels

variable (hg : Stable g (p + n)) {L : Fin p → ℝ} {K : Fin n → ℝ}
local notation "P₀" => actualWPPeripheral g (p + n) hg
local notation "R₀" => actualWPReference g (p + n) hg
local notation "A₀" => Fin.append L K
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "Z₀" => TightSurface jointGeometry g p n L K
local notation "G₀" => geodesics.Geodesic g p n L K

def accepts (D : MulticurveCutData p k) (w : Fin k → ReferenceUnorientedWord (R₀))
    (q : X₀) : Prop :=
  (Static (P₀) w ∧ HasCut hg w D) ∧ ∀ i, Wins q (w i)

theorem measurable_accepts (D : MulticurveCutData p k)
    (w : Fin k → ReferenceUnorientedWord (R₀)) :
    MeasurableSet {q : X₀ | accepts hg D w q} := by
  by_cases h : Static (P₀) w ∧ HasCut hg w D
  · simp only [accepts, h, true_and]
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_wins (w i)
  · simp [accepts, h]

def count (D : MulticurveCutData p k) (F : (Fin k → ℝ) → ℝ≥0∞) (q : X₀) : ℝ≥0∞ :=
  ∑' w : Fin k → ReferenceUnorientedWord (R₀),
    {r : X₀ | accepts hg D w r}.indicator
      (fun r => F (fun i => TightWords.length r (w i))) q

theorem measurable_count (D : MulticurveCutData p k) (F : (Fin k → ℝ) → ℝ≥0∞)
    (hF : Measurable F) : Measurable (count hg D F (L := L) (K := K)) := by
  let _ : Countable (ReferenceUnorientedWord (R₀)) :=
    (show Surjective (referenceUnorientedWord (R := R₀)) from Quot.mk_surjective).countable
  refine Measurable.tsum fun w => ?_
  apply Measurable.indicator _ (measurable_accepts hg D w)
  have hm : Measurable (fun q : X₀ => fun i => TightWords.length q (w i)) :=
    Measurable.of_eval fun i => TightWords.measurable_length (w i)
  exact hF.comp hm

set_option maxHeartbeats 1200000 in
-- The carrier of the actual geodesics varies with the length face.
theorem membership (o : topology.Orbit g p k) (X : Z₀) (γ : Fin k → (G₀) X) :
    topology.orbitMem o X γ ↔
      accepts hg (topology.cut o) (fun i => (γ i).val) (marking g (p + n) (A₀) X) := by
  rw [orbit_iff]
  constructor
  · rintro ⟨⟨hi, ht, hd⟩, hcut⟩
    refine ⟨⟨⟨fun _ _ he => hi (Subtype.ext he), fun i =>
      ⟨(ht i).1, (ht i).2.2⟩, hd⟩, hcut⟩, ?_⟩
    intro i
    refine ⟨(γ i).property, ?_⟩
    intro v hv hp hl
    let c : (G₀) X := ⟨v, hp⟩
    exact congrArg Subtype.val ((ht i).2.1.2 c hv hl)
  rintro ⟨⟨⟨hi, ht, hd⟩, hcut⟩, hw⟩
  refine ⟨⟨fun _ _ he => hi (congrArg Subtype.val he), ?_, hd⟩, hcut⟩
  intro i
  refine ⟨(ht i).1, ⟨(ht i).2.2.1, ?_⟩, (ht i).2⟩
  intro c hc hl
  exact Subtype.ext ((hw i).2 c.val hc c.property hl)

set_option maxHeartbeats 1600000 in
-- Passing to unrestricted words adds only summands whose indicator is zero.
theorem orbit (o : topology.Orbit g p k) (F : (Fin k → ℝ) → ℝ≥0∞) (X : Z₀) :
    topology.orbitSum o F X =
      count hg (topology.cut o) F (marking g (p + n) (A₀) X) := by
  let q := marking g (p + n) (A₀) X
  let W := Fin k → ReferenceUnorientedWord (R₀)
  let U := {w : W | ∀ i, 0 < TightWords.length q (w i)}
  let e : (Fin k → (G₀) X) ≃ U := {
    toFun := fun γ => ⟨fun i => (γ i).val, fun i => (γ i).property⟩
    invFun := fun w i => ⟨w.val i, w.property i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f : W → ℝ≥0∞ := fun w =>
    {r : X₀ | accepts hg (topology.cut o) w r}.indicator
      (fun r => F (fun i => TightWords.length r (w i))) q
  have hu : Function.support f ⊆ U := by
    intro w hw
    by_contra hn
    have h : ¬accepts hg (topology.cut o) w q := fun ha => hn fun i => (ha.2 i).1
    apply hw
    unfold f
    rw [indicator_of_notMem]
    exact h
  change _ = ∑' w, f w
  rw [← tsum_subtype_eq_of_support_subset hu, ← e.tsum_eq]
  unfold TightMulticurveTopology.orbitSum
  refine tsum_congr fun γ => ?_
  unfold f
  by_cases h : topology.orbitMem o X γ
  · rw [ite_eq_left h, indicator_of_mem]
    · rfl
    exact (membership hg o X γ).mp h
  rw [ite_eq_right h, indicator_of_notMem]
  exact mt (membership hg o X γ).mpr h

theorem measurable (o : topology.Orbit g p k) (L : Fin p → ℝ) (K : Fin n → ℝ)
    (F : (Fin k → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (topology.orbitSum o F (L := L) (K := K)) := by
  by_cases h : Nonempty (TightSurface jointGeometry g p n L K)
  · obtain ⟨X⟩ := h
    obtain ⟨hs, hL⟩ := wpSlice_admissible X
    have hm := (exists_marking g (p + n) hs (Fin.append L K) hL).choose_spec.1
    have he : topology.orbitSum o F (L := L) (K := K) =
        count hs (topology.cut o) F (L := L) (K := K) ∘
          (exists_marking g (p + n) hs (Fin.append L K) hL).choose := funext (orbit hs o F)
    rw [he]
    exact (measurable_count hs _ _ hF).comp hm
  let _ : IsEmpty (TightSurface jointGeometry g p n L K) := not_nonempty_iff.mp h
  have he : topology.orbitSum o F (L := L) (K := K) = fun _ => 0 :=
    funext fun X => isEmptyElim X
  rw [he]
  exact measurable_const

end WP.V5.GenuineChildCut.TightMarked
end
