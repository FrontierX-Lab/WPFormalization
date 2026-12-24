import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularLeafTailEvent
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPatchVisits

/-! The deterministic depth-tail event is witnessed on the same unreplaced
retained cubic angle of the original full half-type finite tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

private def angleTreeAddressSmallAngle (ε : ℝ) : AngleTree → List Bool → Prop
  | .nil, _ => False
  | .node p _ _, [] => p.1 ≤ ε ∨ p.2 ≤ ε ∨ Real.pi - (p.1 + p.2) ≤ ε
  | .node _ l _, false :: a => angleTreeAddressSmallAngle ε l a
  | .node _ _ r, true :: a => angleTreeAddressSmallAngle ε r a

private theorem angularAddressCell_iff_angleTreeAddressSmallAngle (ε : ℝ) (s : Shape)
    (x : Coordinates s) (a : List Bool) :
    x ∈ angularAddressCell (originalSmallAngleRoot ε) s a ↔
      angleTreeAddressSmallAngle ε (decode s x) a := by
  induction s generalizing a with
  | nil =>
    cases a <;> exact Iff.rfl
  | node u l r hl hr =>
    cases u
    cases a with
    | nil => exact Iff.rfl
    | cons b a =>
      cases b
      · exact hl (leftCoordinates l r x) a
      · exact hr (rightCoordinates l r x) a

private theorem angleTreeAddressSmallAngle_filled (ε : ℝ) (s : Shape) (x : Coordinates s)
    (c : LeafNodeIndex s → AngleTree) (a : List Bool)
    (h : angleTreeAddressSmallAngle ε (decode s x) a) :
    angleTreeAddressSmallAngle ε (filledAngleTree s x c) a := by
  induction s generalizing a with
  | nil => exact (show False from h).elim
  | node u l r hl hr =>
    cases u
    cases a with
    | nil => exact h
    | cons b a =>
      cases b
      · exact hl (leftCoordinates l r x) (fun i => c (Sum.inl i)) a h
      · exact hr (rightCoordinates l r x) (fun i => c (Sum.inr i)) a h

/-- A cubic small angle seen on the original retained root is present at
the same binary address in the original complete angular tree. -/
theorem ordinarySmallAngleRoot_at_originalAddress (t : StrictFiniteTree (Real.pi / 2))
    (a : List Bool) (ε : ℝ)
    (h : (ordinaryRootReadout t.val).2.1 ∈ angularAddressCell (originalSmallAngleRoot ε)
      (ordinaryRootReadout t.val).1.1 a) :
    t.val ∈ angularAddressEvent (originalSmallAngleRoot ε) a := by
  let r := ordinaryRootReadout t.val
  have h' := (angularAddressCell_iff_angleTreeAddressSmallAngle ε r.1.1 r.2.1 a).mp h
  have hf := angleTreeAddressSmallAngle_filled ε r.1.1 r.2.1
    (fun j => (ordinaryRootContourChildren r j).getD .nil) a h'
  rw [show filledAngleTree r.1.1 r.2.1 (fun j => (ordinaryRootContourChildren r j).getD .nil) =
    decode t.val.1 t.val.2 from actual_ordinary_root_contour_fill t] at hf
  exact (angularAddressCell_iff_angleTreeAddressSmallAngle ε t.val.1 t.val.2 a).mpr hf

private theorem ordinaryRootPatchReadout_strict (t : StrictFiniteTree (Real.pi / 2)) :
    StrictAdmissible (Real.pi / 2) (ordinaryRootReadout t.val).1.1
      (ordinaryRootReadout t.val).2.1 := by
  obtain ⟨⟨s,x⟩,hStrict⟩ := t
  obtain ⟨a,ha⟩ := actualOrdinaryFiniteGraftFibre_cover s x hStrict
  rw [ordinaryRootReadout_eq_on_fibre s a x ha]
  let p : PatchShape := ⟨a.val.skeleton,a.val.red.map Sum.inr⟩
  have hp : ¬RootPortRed p := by
    change a.val.red.map Sum.inr ≠ some (Sum.inl ())
    cases a.val.red <;> simp
  have hc : BlobPatchCell p (splitOrdinaryFiniteGraft s a x).1 := ha.1
  have he : patchIncomingType p = Real.pi / 2 := ite_eq_right hp
  exact he ▸ hc.1

/-- The uniform original angle bound controls large leaf labels in a retained
root patch with at most n cubic vertices, irrespective of the complete child sizes. -/
theorem criticalTreeMeasure_ordinaryRootPatchLeafLabel_tail :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (u : ℝ), 0 ≤ u → ∀ (n : ℕ),
      criticalTreeMeasure (Real.pi / 2)
        {t | StrictAdmissible (Real.pi / 2) t.1 t.2 ∧
          (ordinaryRootReadout t).1.1.numNodes ≤ n ∧
          ∃ i : LeafNodeIndex (ordinaryRootReadout t).1.1,
            (n : ℝ) * u < |angularLeafNodeLabel (ordinaryRootReadout t).1.1
              (ordinaryRootReadout t).2.1 i|} ≤
        (2 : ℝ≥0∞) ^ (n + 1) * (C * ENNReal.ofReal ((Real.pi / 2) * Real.exp (-u / 2))) := by
  obtain ⟨C,hC,h⟩ := criticalTreeMeasure_smallAngleThroughDepth_le
  refine ⟨C,hC,?_⟩
  intro u hu n
  have hHalf : Real.pi / 2 ∈ Ico (0 : ℝ) Real.pi := by
    exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  refine le_trans (measure_mono ?_) (h _ _ hHalf n)
  rintro t ⟨hStrict,hNodes,i,hi⟩
  let r := ordinaryRootReadout t
  have hs := ordinaryRootPatchReadout_strict ⟨t,hStrict⟩
  have hn : (r.1.1.numNodes : ℝ) * u < |angularLeafNodeLabel r.1.1 r.2.1 i| :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hNodes) hu) hi
  obtain ⟨a,ha,hSmall⟩ := angularLeafNodeLabel_large_smallAngle r.1.1 r.2.1 i _ u hs hu hn
  refine Set.mem_iUnion₂.mpr ⟨a,?_ ,?_⟩
  · exact (mem_angularAddressesThrough_iff n a).mpr (ha.le.trans hNodes)
  · exact ordinarySmallAngleRoot_at_originalAddress ⟨t,hStrict⟩ a _ hSmall

end WP.V5.Brownian.BC.OrdinaryOffspring
