import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSubtreeRanks
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities

/-! The weighted law of a finite subtree at a specified physical
preorder rank, with the left subtree size retained exactly. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC
open CoefficientRoot
open WP.V5.BC (Angle)

private def weightedRankFamily (q : ℝ≥0∞) (P : Shape → Prop) [DecidablePred P]
    (i : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  weightedShapeFamily q (fun s => contourRankHits P i s = true) θ

private def weightedVertexCount (q : ℝ≥0∞) (j : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  weightedShapeFamily q (fun s => (contourSubtreeShapes s).length = j) θ

private theorem rank_indicator_decomposition (P : Shape → Prop) [DecidablePred P]
    (i : ℕ) (l r : Shape) (w : ℝ≥0∞) :
    (if contourRankHits P (i+1) (.node () l r) = true then w else 0) =
      (if contourRankHits P i l = true then w else 0) +
        ∑' j : Fin (i+1), if (contourSubtreeShapes l).length = j ∧
          contourRankHits P (i-j.val) r = true then w else 0 := by
  rw [contourRankHits_succ_node]
  by_cases hi : i < (contourSubtreeShapes l).length
  · have hj (j : Fin (i+1)) : (contourSubtreeShapes l).length ≠ j := by
      have hh := j.isLt
      omega
    simp [hi,hj]
  · let j : Fin (i+1) := ⟨(contourSubtreeShapes l).length,Nat.lt_succ_of_le (le_of_not_gt hi)⟩
    have hL (h : contourRankHits P i l = true) : False := hi (contourRankHits_index_lt h)
    rw [tsum_eq_single j]
    · simp [hi,show ¬ contourRankHits P i l = true from hL,j]
    · intro k hk
      have hn : (contourSubtreeShapes l).length ≠ k := fun e => hk (Fin.ext e.symm)
      simp [hn]

private theorem weightedRankFamily_succ (q : ℝ≥0∞) (P : Shape → Prop) [DecidablePred P]
    (i : ℕ) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ < Real.pi) :
    weightedRankFamily q P (i+1) θ =
      (∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedRankFamily q P i p.1 * weightedActualCells q p.2 else 0) +
      ∑' j : Fin (i+1), ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedVertexCount q j.val p.1 * weightedRankFamily q P (i-j.val) p.2 else 0 := by
  let w (l r : Shape) : ℝ≥0∞ := q^(BinaryTree.node () l r).numLeaves *
    WP.V5.BC.cellMeasure θ (.node () l r) univ
  let L (l r : Shape) : ℝ≥0∞ := if contourRankHits P i l = true then w l r else 0
  let R (l r : Shape) (j : Fin (i+1)) : ℝ≥0∞ :=
    if (contourSubtreeShapes l).length = j ∧ contourRankHits P (i-j.val) r = true then w l r else 0
  have hNil : contourRankHits P (i+1) .nil = false := by
    simp [contourRankHits,contourSubtreeShapes]
  have hL : (∑' l : Shape, ∑' r : Shape, L l r) =
      ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedRankFamily q P i p.1 * weightedActualCells q p.2 else 0 := by
    simpa [L,w,weightedRankFamily,weightedShapeFamily,weightedActualCells] using
      actual_branch_weight_of_shape_families q θ hθ (fun s => contourRankHits P i s = true)
        (fun _ => True)
  have hR (j : Fin (i+1)) : (∑' l : Shape, ∑' r : Shape, R l r j) =
      ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedVertexCount q j.val p.1 * weightedRankFamily q P (i-j.val) p.2 else 0 := by
    simpa only [R,w,weightedVertexCount,weightedRankFamily] using
      actual_branch_weight_of_shape_families q θ hθ
        (fun s => (contourSubtreeShapes s).length = j.val) (fun s => contourRankHits P (i-j.val) s = true)
  have hSwap : (∑' l : Shape, ∑' r : Shape, ∑' j : Fin (i+1), R l r j) =
      ∑' j : Fin (i+1), ∑' l : Shape, ∑' r : Shape, R l r j := by
    calc
      _ = ∑' l : Shape, ∑' j : Fin (i+1), ∑' r : Shape, R l r j :=
        tsum_congr (fun _ => ENNReal.tsum_comm)
      _ = _ := ENNReal.tsum_comm
  conv_lhs => unfold weightedRankFamily weightedShapeFamily
  rw [actual_shape_tsum_split]
  simp only [hNil,Bool.false_eq_true,ite_false,zero_add]
  simp_rw [rank_indicator_decomposition P i]
  change (∑' l : Shape, ∑' r : Shape, (L l r + (∑' j : Fin (i+1), R l r j))) = _
  simp_rw [ENNReal.tsum_add]
  rw [hSwap, ←hL]
  congr 1
  exact tsum_congr (fun j => hR j)

private theorem weightedRankFamily_zero (q : ℝ≥0∞) (P : Shape → Prop) [DecidablePred P] (θ : ℝ) :
    weightedRankFamily q P 0 θ = weightedShapeFamily q P θ := by
  unfold weightedRankFamily weightedShapeFamily
  apply tsum_congr
  intro s
  cases s with
  | nil => simp [contourRankHits,contourSubtreeShapes]
  | node u l r => cases u; simp [contourRankHits,contourSubtreeShapes]

private theorem weightedRankFamily_not_admissible (q : ℝ≥0∞) (P : Shape → Prop) [DecidablePred P]
    (i : ℕ) (θ : ℝ) (hθ : θ ∉ Ico 0 Real.pi) : weightedRankFamily q P i θ = 0 := by
  have h (s : Shape) : WP.V5.BC.cellMeasure θ s univ = 0 := by
    rw [WP.V5.BC.cellMeasure,Measure.restrict_apply_univ]
    have he : {x : WP.V5.BC.Coordinates s | WP.V5.BC.Admissible θ s x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro hx
      cases s with
      | nil => exact hθ hx
      | node val l r => cases val; exact hθ ⟨hx.1,hx.2.1⟩
    rw [he,measure_empty]
  simp [weightedRankFamily,weightedShapeFamily,h]

private theorem measurable_weightedRankFamily (q : ℝ≥0∞) (P : Shape → Prop) [DecidablePred P]
    (i : ℕ) : Measurable (weightedRankFamily q P i) := measurable_weightedShapeFamily _ _

/-- A uniform bound on the original weighted shape family transfers to
exactly one depth-first rank by conditioning on the left-subtree size. -/
theorem weightedRankFamily_le_of_root (q : ℝ≥0∞) (P : Shape → Prop) [DecidablePred P] (a : ℝ≥0∞)
    (hRoot : ∀ θ ∈ Ico 0 Real.pi, weightedShapeFamily q P θ ≤ a*weightedActualCells q θ)
    (i : ℕ) (θ : ℝ) : weightedRankFamily q P i θ ≤ a*weightedRankFamily q (fun _ => True) i θ := by
  induction i using Nat.strong_induction_on generalizing θ with
  | h i ih =>
    by_cases hθ : θ ∈ Ico 0 Real.pi
    · cases i with
      | zero =>
        simpa [weightedRankFamily_zero,weightedShapeFamily,weightedActualCells] using hRoot θ hθ
      | succ i =>
        let C (p : Angle) := θ < p.1+p.2 ∧ p.1+p.2 < Real.pi
        have hC : MeasurableSet {p : Angle | C p} :=
          (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
            (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
        have hL : (∫⁻ p : Angle, if C p then weightedRankFamily q P i p.1*weightedActualCells q p.2 else 0) ≤
            a*(∫⁻ p : Angle, if C p then weightedRankFamily q (fun _ => True) i p.1*
              weightedActualCells q p.2 else 0) := by
          have hm : Measurable (fun p : Angle => if C p then weightedRankFamily q (fun _ => True) i p.1*
              weightedActualCells q p.2 else 0) :=
            Measurable.ite hC (((measurable_weightedRankFamily q (fun _ => True) i).comp measurable_fst).mul
              ((weightedActualCells_measurable q).comp measurable_snd)) measurable_const
          rw [←lintegral_const_mul a hm]
          apply lintegral_mono
          intro p
          by_cases h : C p
          · simp only [h,ite_true,←mul_assoc]
            exact mul_le_mul_of_nonneg_right (ih i (Nat.lt_succ_self i) p.1) bot_le
          · simp [h]
        have hR (j : Fin (i+1)) : (∫⁻ p : Angle, if C p then weightedVertexCount q j.val p.1*
            weightedRankFamily q P (i-j.val) p.2 else 0) ≤
            a*(∫⁻ p : Angle, if C p then weightedVertexCount q j.val p.1*
              weightedRankFamily q (fun _ => True) (i-j.val) p.2 else 0) := by
          have hm : Measurable (fun p : Angle => if C p then weightedVertexCount q j.val p.1*
              weightedRankFamily q (fun _ => True) (i-j.val) p.2 else 0) :=
            Measurable.ite hC (((measurable_weightedShapeFamily q
              (fun s => (contourSubtreeShapes s).length = j.val)).comp measurable_fst).mul
                ((measurable_weightedRankFamily q (fun _ => True) (i-j.val)).comp measurable_snd)) measurable_const
          rw [←lintegral_const_mul a hm]
          apply lintegral_mono
          intro p
          by_cases h : C p
          · simp only [h,ite_true,mul_left_comm a]
            exact mul_le_mul_of_nonneg_left (ih (i-j.val) (by omega) p.2) bot_le
          · simp [h]
        rw [weightedRankFamily_succ q P i θ hθ,weightedRankFamily_succ q (fun _ => True) i θ hθ,
          mul_add,←ENNReal.tsum_mul_left]
        exact add_le_add hL (ENNReal.tsum_le_tsum hR)
    · rw [weightedRankFamily_not_admissible q P i θ hθ]
      exact bot_le

private theorem criticalTreeMeasure_rankHits (P : Shape → Prop) [DecidablePred P]
    (i : ℕ) (θ : ℝ) :
    criticalTreeMeasure θ {t : FiniteTree | contourRankHits P i t.1 = true} =
      (ENNReal.ofReal (Fcrit θ))⁻¹ * weightedRankFamily (ENNReal.ofReal xiCrit) P i θ := by
  let A : Set FiniteTree := {t | contourRankHits P i t.1 = true}
  have hA : MeasurableSet A := by
    have hm : Measurable (fun t : FiniteTree => contourRankHits P i t.1) :=
      WP.V5.BC.measurable_sigma_sections _ (fun s => by
        change Measurable (fun _ : Coordinates s => contourRankHits P i s)
        exact measurable_const)
    exact hm (measurableSet_singleton _)
  change criticalTreeMeasure θ A = _
  rw [criticalTreeMeasure,Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul,
    weightedRankFamily,weightedShapeFamily]
  congr 1
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hA,smul_eq_mul]
  by_cases h : contourRankHits P i s = true
  · have he : Sigma.mk s ⁻¹' A = univ := by ext x; simp [A,h]
    simp [he,h,actual_cellMeasure_dictionary]
  · have he : Sigma.mk s ⁻¹' A = ∅ := by ext x; simp [A,h]
    simp [he,h]

/-- The same uniform extreme-child retention controls any fixed
preorder rank on the original critical law. -/
theorem criticalTreeMeasure_rank_extreme_tail :
    ∃ ρ : ℝ≥0∞, ρ < 1 ∧ ∀ θ ∈ Ico 0 Real.pi, ∀ (b : Bool) (k i : ℕ),
      criticalTreeMeasure θ
        {t : FiniteTree | contourRankHits (fun s => k ≤ extremeBranchOfShape b s) i t.1 = true}
          ≤ ρ^k := by
  obtain ⟨ρ,hρ,hTail⟩ := criticalTreeMeasure_extreme_branch_tail
  refine ⟨ρ,hρ,?_⟩
  intro θ hθ b k i
  let P : Shape → Prop := fun s => k ≤ extremeBranchOfShape b s
  have hWeight (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi) :
      weightedActualCells (ENNReal.ofReal xiCrit) φ = ENNReal.ofReal (Fcrit φ) := by
    rw [←actual_treeSeries_dictionary]
    exact CriticalNormalization.actual_critical_series_identification φ hφ
  have hNorm (φ : ℝ) (hφ : φ ∈ Ico 0 Real.pi) :
      ENNReal.ofReal (Fcrit φ) * (ENNReal.ofReal (Fcrit φ))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (criticalF_native_pos φ ⟨hφ.1,hφ.2.le⟩)).ne' ENNReal.ofReal_ne_top
  have hRoot φ (hφ : φ ∈ Ico 0 Real.pi) :
      weightedShapeFamily (ENNReal.ofReal xiCrit) P φ ≤ ρ^k*weightedActualCells (ENNReal.ofReal xiCrit) φ := by
    have h := hTail φ hφ b k
    rw [criticalTreeMeasure_extreme_branch] at h
    change (ENNReal.ofReal (Fcrit φ))⁻¹ * weightedShapeFamily (ENNReal.ofReal xiCrit) P φ ≤ ρ^k at h
    calc
      _ = ENNReal.ofReal (Fcrit φ) *
          ((ENNReal.ofReal (Fcrit φ))⁻¹ * weightedShapeFamily (ENNReal.ofReal xiCrit) P φ) := by
        rw [←mul_assoc,hNorm φ hφ,one_mul]
      _ ≤ ENNReal.ofReal (Fcrit φ) * ρ^k := mul_le_mul_of_nonneg_left h bot_le
      _ = _ := by rw [hWeight φ hφ,mul_comm]
  change criticalTreeMeasure θ {t | contourRankHits P i t.1 = true} ≤ ρ^k
  calc
    _ = (ENNReal.ofReal (Fcrit θ))⁻¹ * weightedRankFamily (ENNReal.ofReal xiCrit) P i θ :=
      criticalTreeMeasure_rankHits P i θ
    _ ≤ (ENNReal.ofReal (Fcrit θ))⁻¹ *
        (ρ^k * weightedRankFamily (ENNReal.ofReal xiCrit) (fun _ => True) i θ) :=
      mul_le_mul_of_nonneg_left (weightedRankFamily_le_of_root _ P _ hRoot i θ) bot_le
    _ = ρ^k * criticalTreeMeasure θ {t | contourRankHits (fun _ => True) i t.1 = true} := by
      rw [criticalTreeMeasure_rankHits]
      ac_rfl
    _ ≤ ρ^k * criticalTreeMeasure θ univ :=
      mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le
    _ = _ := by
      rw [CriticalNormalization.actual_criticalTreeMeasure_univ,
        CriticalNormalization.actual_critical_series_identification θ hθ, mul_comm (ρ^k),
        mul_comm ((ENNReal.ofReal (Fcrit θ))⁻¹), hNorm θ hθ, one_mul]

/-- On the same original fixed-size contour, the longest one-sided run
is bounded by the number of actual ranks times the critical tail,
with the exact fixed-size conditioning denominator. -/
theorem fixedSizeTreeMeasure_max_extreme_tail :
    ∃ ρ : ℝ≥0∞, ρ < 1 ∧ ∀ θ ∈ Ico 0 Real.pi, ∀ (N k : ℕ), 0 < N → 0 < k →
      fixedSizeTreeMeasure θ N
        {t : FiniteTree | k ≤ maxExtremeBranchLength (decode t.1 t.2)} ≤
          (criticalTreeMeasure θ {t : FiniteTree | t.1.numLeaves = N})⁻¹ *
            ((2 * (2 * N - 1) : ℕ) : ℝ≥0∞) * ρ^k := by
  obtain ⟨ρ,hρ,hRank⟩ := criticalTreeMeasure_rank_extreme_tail
  refine ⟨ρ,hρ,?_⟩
  intro θ hθ N k hN hk
  let A : Set FiniteTree := {t | t.1.numLeaves = N}
  let B : Set FiniteTree := {t | k ≤ maxExtremeBranchLength (decode t.1 t.2)}
  let hit (p : Bool × Fin (2*N-1)) : Set FiniteTree :=
    {t | contourRankHits (fun s => k ≤ extremeBranchOfShape p.1 s) p.2.val t.1 = true}
  have hSub : A ∩ B ⊆ ⋃ p, hit p := by
    have hSize (t : FiniteTree) (ht : t ∈ A) : (contourSubtreeShapes t.1).length = 2*N-1 := by
      have hl := contourSubtreeShapes_length t.1
      have ht' : t.1.numLeaves = N := ht
      omega
    rintro t ⟨ha,hb⟩
    obtain ⟨b,i,hi,h⟩ := maxExtremeBranchLength_has_contourRank_of_pos t.1 t.2 hk hb
    exact mem_iUnion.mpr ⟨(b,⟨i,hSize t ha ▸ hi⟩),h⟩
  have hUnion : criticalTreeMeasure θ (A ∩ B) ≤
      ((2 * (2 * N - 1) : ℕ) : ℝ≥0∞) * ρ^k := by
    calc
      _ ≤ criticalTreeMeasure θ (⋃ p, hit p) := measure_mono hSub
      _ ≤ ∑' p : Bool × Fin (2*N-1), criticalTreeMeasure θ (hit p) := measure_iUnion_le hit
      _ ≤ ∑' _ : Bool × Fin (2*N-1), ρ^k :=
        ENNReal.tsum_le_tsum (fun p => hRank θ hθ p.1 k p.2.val)
      _ = _ := by
        rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
          Fintype.card_bool,Fintype.card_fin]
  change fixedSizeTreeMeasure θ N B ≤ (criticalTreeMeasure θ A)⁻¹ * _ * _
  rw [←CriticalNormalization.actual_fixedSize_is_critical_conditioning θ hθ N hN,
    ProbabilityTheory.cond_apply (measurableSet_nonrootSize N),mul_assoc]
  exact mul_le_mul_of_nonneg_left hUnion bot_le

end WP.V5.Brownian.BC
