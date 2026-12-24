import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSmallAngleRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.AnglesAtVertices
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities

/-! Measurable small-angle estimates on the original size-conditioned
angular tree, with every actual cubic vertex included. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open MeasureTheory Set
open scoped ENNReal Classical

namespace WP.V5.Brownian.BC
open CoefficientRoot CyclicReroot VertexRoot

private def actualContourRankEvent (P : (s : Shape) → Set (Coordinates s)) (i : ℕ) : Set FiniteTree :=
  {t | t.2 ∈ contourRankCell P t.1 i}

private theorem measurableSet_actualContourRankEvent (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (i : ℕ) : MeasurableSet (actualContourRankEvent P i) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun s => measurableSet_contourRankCell P hP s i

private theorem criticalTreeMeasure_rankCell (P : (s : Shape) → Set (Coordinates s))
    (hP : ∀ s, MeasurableSet (P s)) (i : ℕ) (θ : ℝ) :
    criticalTreeMeasure θ (actualContourRankEvent P i) =
      (ENNReal.ofReal (Fcrit θ))⁻¹ * weightedRankCell (ENNReal.ofReal xiCrit) P i θ := by
  let A := actualContourRankEvent P i
  have hA : MeasurableSet A := measurableSet_actualContourRankEvent P hP i
  change criticalTreeMeasure θ A = _
  rw [criticalTreeMeasure,Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul,
    weightedRankCell,weightedCellFamily]
  congr 1
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hA,smul_eq_mul]
  have he : Sigma.mk s ⁻¹' A = contourRankCell P s i := rfl
  rw [he,actual_cellMeasure_dictionary]

private theorem criticalTreeMeasure_rankCell_smallAngle :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε θ : ℝ, θ ∈ Ico 0 Real.pi → ∀ i : ℕ,
      criticalTreeMeasure θ (actualContourRankEvent (originalSmallAngleRoot ε) i) ≤
        C*ENNReal.ofReal ε := by
  obtain ⟨C,hC,hRoot⟩ := weighted_originalSmallAngleRoot_le
  refine ⟨C,hC,?_⟩
  intro ε θ hθ i
  let P := originalSmallAngleRoot ε
  let w := ENNReal.ofReal xiCrit
  let c := C*ENNReal.ofReal ε
  have hMass : weightedActualCells w θ = ENNReal.ofReal (Fcrit θ) := by
    rw [←actual_treeSeries_dictionary]
    exact CriticalNormalization.actual_critical_series_identification θ hθ
  have hF : (0:ℝ≥0∞) < ENNReal.ofReal (Fcrit θ) :=
    ENNReal.ofReal_pos.mpr (criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩)
  calc
    _ = (ENNReal.ofReal (Fcrit θ))⁻¹ * weightedRankCell w P i θ :=
      criticalTreeMeasure_rankCell P (measurableSet_originalSmallAngleRoot ε) i θ
    _ ≤ (ENNReal.ofReal (Fcrit θ))⁻¹ * (c*weightedRankCell w (fun _ => univ) i θ) :=
      mul_le_mul_of_nonneg_left
        (weightedRankCell_le_of_root w P (measurableSet_originalSmallAngleRoot ε) c (hRoot ε) i θ) bot_le
    _ ≤ (ENNReal.ofReal (Fcrit θ))⁻¹ * (c*weightedActualCells w θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (weightedCellFamily_le_weightedActualCells w _ θ) bot_le) bot_le
    _ = c := by
      rw [hMass,mul_left_comm,ENNReal.inv_mul_cancel hF.ne' ENNReal.ofReal_ne_top,mul_one]

/-- Some original cubic angle is at most ε, detected along the true
depth-first order of the original weighted angular coordinates. -/
def originalContourSmallAngleEvent (ε : ℝ) : Set FiniteTree :=
  ⋃ i : ℕ, actualContourRankEvent (originalSmallAngleRoot ε) i

theorem measurableSet_originalContourSmallAngleEvent (ε : ℝ) :
    MeasurableSet (originalContourSmallAngleEvent ε) :=
  MeasurableSet.iUnion (measurableSet_actualContourRankEvent _ (measurableSet_originalSmallAngleRoot ε))

private theorem smallCubicAngle_has_rank (ε : ℝ) (s : Shape) (x : Coordinates s)
    (j : CubicIndex s) (h : (cubicAngles s x j).1 ≤ ε ∨ (cubicAngles s x j).2 ≤ ε ∨
      Real.pi-((cubicAngles s x j).1+(cubicAngles s x j).2) ≤ ε) :
    ∃ i < (contourSubtreeShapes s).length, x ∈ contourRankCell (originalSmallAngleRoot ε) s i := by
  induction s with
  | nil => exact Empty.elim j
  | node u l r hl hr =>
    cases u
    rcases j with _ | (j | j)
    · refine ⟨0,by simp [contourSubtreeShapes],?_⟩
      exact h
    · obtain ⟨i,hi,hm⟩ := hl (leftCoordinates l r x) j h
      refine ⟨i+1,?_,?_⟩
      · simp only [contourSubtreeShapes,List.length_cons,List.length_append]
        omega
      · simpa only [contourRankCell,hi,ite_true,mem_preimage] using hm
    · obtain ⟨i,hi,hm⟩ := hr (rightCoordinates l r x) j h
      refine ⟨(contourSubtreeShapes l).length+i+1,?_,?_⟩
      · simp only [contourSubtreeShapes,List.length_cons,List.length_append]
        omega
      · have hn : ¬ (contourSubtreeShapes l).length+i < (contourSubtreeShapes l).length := by omega
        simpa only [contourRankCell,hn,ite_false,mem_preimage,Nat.add_sub_cancel_left] using hm

/-- On the complement, every actual cubic coordinate supplies the three
lower bounds required in the geometric contour comparison. -/
theorem actual_cubicAngles_gt_of_not_small (ε : ℝ) (t : FiniteTree)
    (ht : t ∉ originalContourSmallAngleEvent ε) (j : CubicIndex t.1) :
    ε < (cubicAngles t.1 t.2 j).1 ∧ ε < (cubicAngles t.1 t.2 j).2 ∧
      ε < Real.pi-((cubicAngles t.1 t.2 j).1+(cubicAngles t.1 t.2 j).2) := by
  have hBad (h : (cubicAngles t.1 t.2 j).1 ≤ ε ∨ (cubicAngles t.1 t.2 j).2 ≤ ε ∨
      Real.pi-((cubicAngles t.1 t.2 j).1+(cubicAngles t.1 t.2 j).2) ≤ ε) : False := by
    obtain ⟨i,_,hi⟩ := smallCubicAngle_has_rank ε t.1 t.2 j h
    exact ht (mem_iUnion.mpr ⟨i,hi⟩)
  exact ⟨lt_of_not_ge (fun h => hBad (Or.inl h)), lt_of_not_ge (fun h => hBad (Or.inr (Or.inl h))),
    lt_of_not_ge (fun h => hBad (Or.inr (Or.inr h)))⟩

/-- Under the original fixed-size law the small-angle event costs at
most a constant times the number of actual ranks and the angle cutoff,
divided by the exact critical size atom. -/
theorem fixedSizeTreeMeasure_original_small_angle_bound :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε θ : ℝ, θ ∈ Ico 0 Real.pi → ∀ N : ℕ, 0 < N →
      fixedSizeTreeMeasure θ N (originalContourSmallAngleEvent ε) ≤
        (criticalTreeMeasure θ {t : FiniteTree | t.1.numLeaves = N})⁻¹ *
          ((2*N-1 : ℕ):ℝ≥0∞)*(C*ENNReal.ofReal ε) := by
  obtain ⟨C,hC,hRank⟩ := criticalTreeMeasure_rankCell_smallAngle
  refine ⟨C,hC,?_⟩
  intro ε θ hθ N hN
  let A : Set FiniteTree := {t | t.1.numLeaves = N}
  let B := originalContourSmallAngleEvent ε
  let hit (i : Fin (2*N-1)) := actualContourRankEvent (originalSmallAngleRoot ε) i.val
  have hSub : A ∩ B ⊆ ⋃ i, hit i := by
    rintro t ⟨ha,hb⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    have hn : i < (contourSubtreeShapes t.1).length := by
      by_contra! hn
      exact (show t.2 ∈ (∅ : Set (Coordinates t.1)) by
        rw [←contourRankCell_eq_empty_of_le _ _ _ hn]
        exact hi).elim
    have ht : t.1.numLeaves = N := ha
    have hLength := contourSubtreeShapes_length t.1
    exact mem_iUnion.mpr ⟨⟨i,by omega⟩,hi⟩
  have hUnion : criticalTreeMeasure θ (A ∩ B) ≤ ((2*N-1 : ℕ):ℝ≥0∞)*(C*ENNReal.ofReal ε) := by
    calc
      _ ≤ criticalTreeMeasure θ (⋃ i, hit i) := measure_mono hSub
      _ ≤ ∑' i : Fin (2*N-1), criticalTreeMeasure θ (hit i) := measure_iUnion_le hit
      _ ≤ ∑' _ : Fin (2*N-1), C*ENNReal.ofReal ε :=
        ENNReal.tsum_le_tsum (fun i => hRank ε θ hθ i.val)
      _ = _ := by rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  change fixedSizeTreeMeasure θ N B ≤ (criticalTreeMeasure θ A)⁻¹ * _ * _
  rw [←CriticalNormalization.actual_fixedSize_is_critical_conditioning θ hθ N hN,
    ProbabilityTheory.cond_apply (measurableSet_nonrootSize N),mul_assoc]
  exact mul_le_mul_of_nonneg_left hUnion bot_le

end WP.V5.Brownian.BC
