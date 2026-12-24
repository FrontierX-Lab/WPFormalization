import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularLabelTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularAddressProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularCyclicLabels

/-! A large signed label at a physical retained leaf forces a small angle
within the cubic part of the same patch, along an actual short address. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot

open Common VertexRoot Set MeasureTheory
open scoped ENNReal
open WP.V5.Brownian.BC.Geometry

/-- A retained leaf label exceeding the bound for its physical depth
comes from a small cubic angle in the very same retained tree. -/
theorem angularLeafNodeLabel_large_smallAngle (s : Shape) (x : Coordinates s)
    (i : LeafNodeIndex s) (θ u : ℝ) (hx : StrictAdmissible θ s x) (hu : 0 ≤ u)
    (h : (s.numNodes : ℝ) * u < |angularLeafNodeLabel s x i|) :
    ∃ a : List Bool, a.length < s.numNodes ∧
      x ∈ angularAddressCell (originalSmallAngleRoot ((Real.pi / 2) * Real.exp (-u / 2))) s a := by
  induction s generalizing θ with
  | nil => simp [BinaryTree.numNodes,angularLeafNodeLabel] at h
  | node w l r hl hr =>
    cases w
    let p := firstAngles l r x
    let xL := leftCoordinates l r x
    let xR := rightCoordinates l r x
    let ε := (Real.pi / 2) * Real.exp (-u / 2)
    obtain ⟨_,_,hL,hR,_,hSum,hStrictL,hStrictR⟩ := hx
    have hSumNodes : ((.node () l r : Shape).numNodes : ℝ) =
        (l.numNodes : ℝ) + r.numNodes + 1 := by simp [BinaryTree.numNodes]
    rcases i with i | i
    · change ((.node () l r : Shape).numNodes : ℝ) * u <
        |leftLabelIncrement p.1 p.2 + angularLeafNodeLabel l xL i| at h
      by_cases hb : u < |leftLabelIncrement p.1 p.2|
      · refine ⟨[],by simp [BinaryTree.numNodes],?_⟩
        rw [angularAddressCell_nil]
        change p.1 ≤ ε ∨ p.2 ≤ ε ∨ Real.pi - (p.1 + p.2) ≤ ε
        exact angularLabelIncrement_abs_large_cubic false p.1 p.2 u hL hR hSum hb
      · have hChild : (l.numNodes : ℝ) * u < |angularLeafNodeLabel l xL i| := by
          have ha := abs_add_le (leftLabelIncrement p.1 p.2) (angularLeafNodeLabel l xL i)
          have hn : 0 ≤ (r.numNodes : ℝ) * u := by positivity
          rw [hSumNodes] at h
          nlinarith
        obtain ⟨a,ha,hSmall⟩ := hl xL i p.1 hStrictL hChild
        refine ⟨false :: a,?_ ,hSmall⟩
        simp only [List.length_cons,BinaryTree.numNodes]
        omega
    · change ((.node () l r : Shape).numNodes : ℝ) * u <
        |rightLabelIncrement p.1 p.2 + angularLeafNodeLabel r xR i| at h
      by_cases hb : u < |rightLabelIncrement p.1 p.2|
      · refine ⟨[],by simp [BinaryTree.numNodes],?_⟩
        rw [angularAddressCell_nil]
        change p.1 ≤ ε ∨ p.2 ≤ ε ∨ Real.pi - (p.1 + p.2) ≤ ε
        exact angularLabelIncrement_abs_large_cubic true p.1 p.2 u hL hR hSum hb
      · have hChild : (r.numNodes : ℝ) * u < |angularLeafNodeLabel r xR i| := by
          have ha := abs_add_le (rightLabelIncrement p.1 p.2) (angularLeafNodeLabel r xR i)
          have hn : 0 ≤ (l.numNodes : ℝ) * u := by positivity
          rw [hSumNodes] at h
          nlinarith
        obtain ⟨a,ha,hSmall⟩ := hr xR i p.2 hStrictR hChild
        refine ⟨true :: a,?_ ,hSmall⟩
        simp only [List.length_cons,BinaryTree.numNodes]
        omega

/-- The tail of the maximum of the actual finite leaf labels follows from
the true uniform small-angle estimate on the original finite tree. -/
theorem criticalTreeMeasure_allLeafLabel_bound (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ,
      criticalTreeMeasure θ
        {t | StrictAdmissible θ t.1 t.2 ∧ t.1.numNodes ≤ n ∧
          ∃ i : LeafNodeIndex t.1, (n : ℝ) * u < |angularLeafNodeLabel t.1 t.2 i|} ≤
        (2 : ℝ≥0∞) ^ (n + 1) * (C * ENNReal.ofReal ((Real.pi / 2) * Real.exp (-u / 2))) := by
  obtain ⟨C,hC,h⟩ := criticalTreeMeasure_smallAngleThroughDepth_le
  refine ⟨C,hC,?_⟩
  intro u hu n
  refine le_trans (measure_mono ?_) (h _ θ hθ n)
  rintro t ⟨hStrict,hNodes,i,hi⟩
  have hlt : (t.1.numNodes : ℝ) * u < |angularLeafNodeLabel t.1 t.2 i| :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hNodes) hu) hi
  obtain ⟨a,ha,hSmall⟩ := angularLeafNodeLabel_large_smallAngle t.1 t.2 i θ u hStrict hu hlt
  apply Set.mem_iUnion₂.mpr
  exact ⟨a,(mem_angularAddressesThrough_iff n a).mpr (ha.le.trans hNodes),hSmall⟩

end WP.V5.Brownian.BC.CyclicReroot
