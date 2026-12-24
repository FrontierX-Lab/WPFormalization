import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSubtreeRanks
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MeasuredCellConvolution

/-! A measurable angular event at a specified original preorder rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open MeasureTheory Set
open scoped ENNReal Classical

namespace WP.V5.Brownian.BC
open CoefficientRoot
open WP.V5.BC (Angle splitBranch)

def contourRankCell (P : (s : Shape) → Set (Coordinates s)) : (s : Shape) → ℕ → Set (Coordinates s)
  | s,0 => P s
  | .nil,_+1 => ∅
  | .node () l r,i+1 => if i < (contourSubtreeShapes l).length then
      leftCoordinates l r ⁻¹' contourRankCell P l i
    else rightCoordinates l r ⁻¹' contourRankCell P r (i-(contourSubtreeShapes l).length)

theorem measurableSet_contourRankCell (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (s : Shape) (i : ℕ) : MeasurableSet (contourRankCell P s i) := by
  induction s generalizing i with
  | nil => cases i with | zero => exact hP _ | succ i => exact MeasurableSet.empty
  | node u l r hl hr =>
    cases u
    cases i with
    | zero => exact hP _
    | succ i =>
      rw [contourRankCell]
      split
      · exact (hl i).preimage (splitBranch l r).measurable.snd.fst
      · exact (hr _).preimage (splitBranch l r).measurable.snd.snd

/-- A rank section only has mass when the actual rank exists. -/
theorem contourRankCell_eq_empty_of_le (P : (s : Shape) → Set (Coordinates s))
    (s : Shape) (i : ℕ) (hi : (contourSubtreeShapes s).length ≤ i) :
    contourRankCell P s i = ∅ := by
  induction s generalizing i with
  | nil =>
    cases i with
    | zero => simp [contourSubtreeShapes] at hi
    | succ i => rfl
  | node u l r hl hr =>
    cases u
    cases i with
    | zero => simp [contourSubtreeShapes] at hi
    | succ i =>
      simp only [contourSubtreeShapes,List.length_cons,List.length_append] at hi
      rw [contourRankCell,ite_eq_right (by omega),hr _ (by omega),preimage_empty]

private def sizeCell (j : ℕ) (s : Shape) : Set (Coordinates s) :=
  if (contourSubtreeShapes s).length = j then univ else ∅

private theorem measurableSet_sizeCell (j : ℕ) (s : Shape) : MeasurableSet (sizeCell j s) := by
  unfold sizeCell
  split <;> simp

def weightedRankCell (q : ℝ≥0∞) (P : (s : Shape) → Set (Coordinates s)) (i : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  weightedCellFamily q (fun s => contourRankCell P s i) θ

private theorem rank_node_mass_split (q : ℝ≥0∞) (P : (s : Shape) → Set (Coordinates s)) (i : ℕ)
    (l r : Shape) (θ : ℝ) :
    let M := WP.V5.BC.cellMeasure θ (.node () l r)
    let w := q^(BinaryTree.node () l r).numLeaves
    w*M (contourRankCell P (.node () l r) (i+1)) =
      w*M ((splitBranch l r) ⁻¹' ((univ : Set Angle) ×ˢ contourRankCell P l i ×ˢ univ)) +
        ∑' j : Fin (i+1), w*M ((splitBranch l r) ⁻¹'
          ((univ : Set Angle) ×ˢ sizeCell j.val l ×ˢ contourRankCell P r (i-j.val))) := by
  intro M w
  change w*M (contourRankCell P (.node () l r) (i+1)) =
    w*M ((splitBranch l r) ⁻¹' ((univ : Set Angle) ×ˢ contourRankCell P l i ×ˢ univ)) +
      ∑' j : Fin (i+1), w*M ((splitBranch l r) ⁻¹'
        ((univ : Set Angle) ×ˢ sizeCell j.val l ×ˢ contourRankCell P r (i-j.val)))
  have HLeft : (splitBranch l r) ⁻¹' ((univ : Set Angle) ×ˢ contourRankCell P l i ×ˢ univ) =
      leftCoordinates l r ⁻¹' contourRankCell P l i := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, true_and, and_true, WP.V5.BC.splitBranch_apply]
    rfl
  have HRight (B : Set (Coordinates r)) : (splitBranch l r) ⁻¹'
      ((univ : Set Angle) ×ˢ (univ : Set (Coordinates l)) ×ˢ B) = rightCoordinates l r ⁻¹' B := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, true_and, WP.V5.BC.splitBranch_apply]
    rfl
  by_cases hi : i < (contourSubtreeShapes l).length
  · have hj (j : Fin (i+1)) : (contourSubtreeShapes l).length ≠ j := by have := j.isLt; omega
    simp [contourRankCell,hi,HLeft,sizeCell,hj]
  · let j : Fin (i+1) := ⟨(contourSubtreeShapes l).length,Nat.lt_succ_of_le (le_of_not_gt hi)⟩
    have hL := contourRankCell_eq_empty_of_le P l i (le_of_not_gt hi)
    rw [tsum_eq_single j]
    · simp [contourRankCell,hi,HRight,hL,sizeCell,j]
    · intro k hk
      have hN : (contourSubtreeShapes l).length ≠ k := fun e => hk (Fin.ext e.symm)
      simp [sizeCell,hN]

/-- The original successor rank splits with the exact number of
vertices in the left subtree retained as a separate Borel section. -/
theorem weightedRankCell_succ (q : ℝ≥0∞) (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (i : ℕ) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ < Real.pi) :
    weightedRankCell q P (i+1) θ =
      (∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedRankCell q P i p.1*weightedActualCells q p.2 else 0) +
      ∑' j : Fin (i+1), ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedCellFamily q (sizeCell j.val) p.1*weightedRankCell q P (i-j.val) p.2 else 0 := by
  let M (l r : Shape) := WP.V5.BC.cellMeasure θ (.node () l r)
  let w (l r : Shape) := q^(BinaryTree.node () l r).numLeaves
  let L (l r : Shape) := w l r * M l r ((splitBranch l r) ⁻¹'
    ((univ : Set Angle) ×ˢ contourRankCell P l i ×ˢ univ))
  let R (l r : Shape) (j : Fin (i+1)) := w l r * M l r ((splitBranch l r) ⁻¹'
    ((univ : Set Angle) ×ˢ sizeCell j.val l ×ˢ contourRankCell P r (i-j.val)))
  have hL : (∑' l : Shape, ∑' r : Shape, L l r) =
      ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedRankCell q P i p.1*weightedActualCells q p.2 else 0 := by
    simpa only [L,M,w,mem_univ,true_and,weightedRankCell,weightedCellFamily_univ] using
      actual_branch_weight_of_cell_families q θ hθ univ
        (fun s => contourRankCell P s i) (fun _ => univ) MeasurableSet.univ
        (fun s => measurableSet_contourRankCell P hP s i) (fun _ => MeasurableSet.univ)
  have hR (j : Fin (i+1)) : (∑' l : Shape, ∑' r : Shape, R l r j) =
      ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedCellFamily q (sizeCell j.val) p.1*weightedRankCell q P (i-j.val) p.2 else 0 := by
    simpa only [R,M,w,mem_univ,true_and,weightedRankCell] using
      actual_branch_weight_of_cell_families q θ hθ univ
        (sizeCell j.val) (fun s => contourRankCell P s (i-j.val)) MeasurableSet.univ
        (measurableSet_sizeCell _) (fun s => measurableSet_contourRankCell P hP s _)
  have hSwap : (∑' l : Shape, ∑' r : Shape, ∑' j : Fin (i+1), R l r j) =
      ∑' j : Fin (i+1), ∑' l : Shape, ∑' r : Shape, R l r j := by
    calc
      _ = ∑' l : Shape, ∑' j : Fin (i+1), ∑' r : Shape, R l r j :=
        tsum_congr (fun _ => ENNReal.tsum_comm)
      _ = _ := ENNReal.tsum_comm
  conv_lhs => unfold weightedRankCell weightedCellFamily
  rw [actual_shape_tsum_split]
  have hNil : contourRankCell P .nil (i+1) = ∅ := rfl
  simp only [hNil,measure_empty,mul_zero,zero_add]
  simp_rw [rank_node_mass_split]
  change (∑' l : Shape, ∑' r : Shape, (L l r + (∑' j : Fin (i+1), R l r j))) = _
  simp_rw [ENNReal.tsum_add]
  rw [hSwap,←hL]
  congr 1
  exact tsum_congr hR

theorem actual_weightedCells_zero_outside_incoming (q : ℝ≥0∞) (θ : ℝ) (hθ : θ ∉ Ico 0 Real.pi) :
    weightedActualCells q θ = 0 := by
  have h (s : Shape) : WP.V5.BC.cellMeasure θ s = 0 := by
    unfold WP.V5.BC.cellMeasure
    have hEmpty : {x : Coordinates s | WP.V5.BC.Admissible θ s x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro hx
      cases s with
      | nil => exact hθ hx
      | node val l r => cases val; exact hθ ⟨hx.1,hx.2.1⟩
    rw [hEmpty,Measure.restrict_empty]
  simp [weightedActualCells,h]

theorem weightedCellFamily_le_weightedActualCells (q : ℝ≥0∞)
    (P : (s : Shape) → Set (Coordinates s)) (θ : ℝ) :
    weightedCellFamily q P θ ≤ weightedActualCells q θ :=
  ENNReal.tsum_le_tsum (fun _ => mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le)

/-- A uniform bound on an actual angle-cell event at a root transfers
to any fixed original preorder rank with that same bound. -/
theorem weightedRankCell_le_of_root (q : ℝ≥0∞) (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (a : ℝ≥0∞)
    (hRoot : ∀ θ ∈ Ico 0 Real.pi, weightedCellFamily q P θ ≤ a*weightedActualCells q θ)
    (i : ℕ) (θ : ℝ) :
    weightedRankCell q P i θ ≤ a*weightedRankCell q (fun _ => univ) i θ := by
  induction i using Nat.strong_induction_on generalizing θ with
  | h i ih =>
    by_cases hθ : θ ∈ Ico 0 Real.pi
    · cases i with
      | zero =>
        simpa only [weightedRankCell, contourRankCell, weightedCellFamily_univ] using hRoot θ hθ
      | succ i =>
        let C (p : Angle) := θ < p.1+p.2 ∧ p.1+p.2 < Real.pi
        have hC : MeasurableSet {p : Angle | C p} :=
          (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
            (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
        have hRank (i : ℕ) : Measurable (weightedRankCell q (fun _ => univ) i) :=
          measurable_weightedCellFamily q _ (fun s => measurableSet_contourRankCell _
            (fun _ => MeasurableSet.univ) s i)
        have hL : (∫⁻ p : Angle, if C p then weightedRankCell q P i p.1*weightedActualCells q p.2 else 0) ≤
            a*(∫⁻ p : Angle, if C p then weightedRankCell q (fun _ => univ) i p.1*
              weightedActualCells q p.2 else 0) := by
          have hm : Measurable (fun p : Angle => if C p then weightedRankCell q (fun _ => univ) i p.1*
              weightedActualCells q p.2 else 0) :=
            Measurable.ite hC (((hRank i).comp measurable_fst).mul
              ((weightedActualCells_measurable q).comp measurable_snd)) measurable_const
          rw [←lintegral_const_mul a hm]
          apply lintegral_mono
          intro p
          by_cases h : C p
          · simp only [h,ite_true,←mul_assoc]
            exact mul_le_mul_of_nonneg_right (ih i (Nat.lt_succ_self i) p.1) bot_le
          · simp [h]
        have hR (j : Fin (i+1)) :
            (∫⁻ p : Angle, if C p then weightedCellFamily q (sizeCell j.val) p.1*
              weightedRankCell q P (i-j.val) p.2 else 0) ≤
              a*(∫⁻ p : Angle, if C p then weightedCellFamily q (sizeCell j.val) p.1*
                weightedRankCell q (fun _ => univ) (i-j.val) p.2 else 0) := by
          have hm : Measurable (fun p : Angle => if C p then weightedCellFamily q (sizeCell j.val) p.1*
              weightedRankCell q (fun _ => univ) (i-j.val) p.2 else 0) :=
            Measurable.ite hC (((measurable_weightedCellFamily q _ (measurableSet_sizeCell j.val)).comp
              measurable_fst).mul ((hRank _).comp measurable_snd)) measurable_const
          rw [←lintegral_const_mul a hm]
          apply lintegral_mono
          intro p
          by_cases h : C p
          · simp only [h,ite_true,mul_left_comm a]
            exact mul_le_mul_of_nonneg_left (ih (i-j.val) (by omega) p.2) bot_le
          · simp [h]
        rw [weightedRankCell_succ q P hP i θ hθ,
          weightedRankCell_succ q (fun _ => univ) (fun _ => MeasurableSet.univ) i θ hθ,
          mul_add,←ENNReal.tsum_mul_left]
        exact add_le_add hL (ENNReal.tsum_le_tsum hR)
    · have hZero : weightedRankCell q P i θ = 0 := by
        apply nonpos_iff_eq_zero.mp
        exact (weightedCellFamily_le_weightedActualCells q _ θ).trans_eq
          (actual_weightedCells_zero_outside_incoming q θ hθ)
      rw [hZero]
      exact bot_le

end WP.V5.Brownian.BC
