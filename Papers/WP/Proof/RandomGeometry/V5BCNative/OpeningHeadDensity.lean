import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellDictionary

/-! The first two actual angular labels, with the exact finite
normalization used in the height estimate of (O.1). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory
open scoped ENNReal Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Brownian.BC.CoefficientRoot

abbrev Pair := ℝ × ℝ

/-- Read the literal first ordered child angles in the original BC tree. -/
def openingHeadAngles : FiniteTree → Pair
  | ⟨.nil,_⟩ => (0,0)
  | ⟨.node () l r,x⟩ => firstAngles l r x

theorem openingHeadAngles_measurable : Measurable openingHeadAngles := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  cases s with
  | nil => exact measurable_const
  | node a l r =>
    cases a
    change Measurable (firstAngles l r)
    rw [show firstAngles l r = Prod.fst ∘ WP.V5.BC.splitBranch l r by
      funext x; exact (congrArg Prod.fst (WP.V5.BC.splitBranch_apply l r x)).symm]
    exact measurable_fst.comp (WP.V5.BC.splitBranch l r).measurable

private def validHead (p : Pair) : Prop := 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi

private theorem measurableSet_validHead : MeasurableSet {p : Pair | validHead p} :=
  (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)

private theorem original_branch_head_lintegral (l r : Shape) {B : Set Pair} (hB : MeasurableSet B) :
    (cellMeasure 0 (.node () l r)).map (firstAngles l r) B =
      ∫⁻ p in B, if validHead p then cellMeasure p.1 l univ * cellMeasure p.2 r univ else 0 := by
  classical
  let D := WP.V5.BC.branchDomain 0 l r
  let swap := WP.V5.BC.splitBranch l r
  have hSplit : firstAngles l r = Prod.fst ∘ swap := by
    funext x
    exact (congrArg Prod.fst (WP.V5.BC.splitBranch_apply l r x)).symm
  rw [hSplit,← Measure.map_map measurable_fst swap.measurable,
    ← actual_cellMeasure_dictionary,WP.V5.BC.map_cellMeasure_splitBranch,
    Measure.map_apply measurable_fst hB,Measure.restrict_apply (measurable_fst hB),
    Measure.prod_apply ((measurable_fst hB).inter (WP.V5.BC.measurableSet_branchDomain 0 l r)),
    ← lintegral_indicator hB]
  apply lintegral_congr
  intro p
  rw [indicator_apply]
  by_cases hPt : p ∈ B
  · rw [ite_eq_left hPt]
    by_cases hp : validHead p
    · have hFib : Prod.mk p ⁻¹' ((Prod.fst ⁻¹' B) ∩ D) =
          {x : Coordinates l | WP.V5.BC.Admissible p.1 l x} ×ˢ
            {x : Coordinates r | WP.V5.BC.Admissible p.2 r x} := by
        ext x
        simp only [validHead] at hp
        simp only [D,mem_preimage,mem_inter_iff,WP.V5.BC.branchDomain,mem_ofPred_eq,
          mem_prod,hPt,true_and,le_rfl,Real.pi_pos,hp.1,hp.2]
      rw [hFib,Measure.prod_prod,ite_eq_left hp,← actual_cellMeasure_dictionary p.1 l,
        ← actual_cellMeasure_dictionary p.2 r]
      simp only [WP.V5.BC.cellMeasure,Measure.restrict_apply_univ]
    · have hFib : Prod.mk p ⁻¹' ((Prod.fst ⁻¹' B) ∩ D) = ∅ := by
        ext x
        simp only [D,mem_preimage,mem_inter_iff,WP.V5.BC.branchDomain,mem_ofPred_eq,
          mem_empty_iff_false,iff_false]
        intro hx
        exact hp ⟨hx.2.2.2.1,hx.2.2.2.2.1⟩
      rw [hFib,measure_empty,ite_eq_right hp]
  · have hFib : Prod.mk p ⁻¹' ((Prod.fst ⁻¹' B) ∩ D) = ∅ := by
      ext x
      simp [hPt]
    rw [hFib,measure_empty,ite_eq_right hPt]

private theorem original_head_child_sizes_eq (N : ℕ) (p : Pair) :
    (∑' l : Shape, ∑' r : Shape, if l.numLeaves+r.numLeaves = N then
      cellMeasure p.1 l univ * cellMeasure p.2 r univ else 0) =
      ∑ j ∈ Finset.range (N+1), treeCoefficient j p.1 * treeCoefficient (N-j) p.2 := by
  classical
  let a (l : Shape) := cellMeasure p.1 l univ
  let b (r : Shape) := cellMeasure p.2 r univ
  have h (l r : Shape) :
      (if l.numLeaves+r.numLeaves = N then a l*b r else 0) =
        ∑ j ∈ Finset.range (N+1),
          if l.numLeaves = j ∧ r.numLeaves = N-j then a l*b r else 0 := by
    by_cases he : l.numLeaves+r.numLeaves = N
    · rw [ite_eq_left he,Finset.sum_eq_single l.numLeaves]
      · rw [ite_eq_left ⟨rfl, by omega⟩]
      · intro j _ hj
        exact ite_eq_right (fun h => hj h.1.symm)
      · intro hn
        exact (hn (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right he]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      apply ite_eq_right
      intro hs
      have hJ := Finset.mem_range.mp hj
      omega
  change (∑' l : Shape, ∑' r : Shape, if l.numLeaves+r.numLeaves = N then a l*b r else 0) = _
  simp_rw [h, Summable.tsum_finsetSum (L:=.unconditional _) (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro j _
  have eq (l r : Shape) :
      (if l.numLeaves = j ∧ r.numLeaves = N-j then a l*b r else 0) =
        (if l.numLeaves = j then a l else 0) * (if r.numLeaves = N-j then b r else 0) := by
    by_cases hl : l.numLeaves = j <;> by_cases hr : r.numLeaves = N-j <;> simp [hl,hr]
  simp_rw [eq,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  rfl

private def unnormalizedHeadDensity (N : ℕ) (p : Pair) : ℝ≥0∞ :=
  if validHead p then ∑ j ∈ Finset.range (N+1), treeCoefficient j p.1 * treeCoefficient (N-j) p.2
  else 0

private theorem measurable_treeCoefficient_native (N : ℕ) : Measurable (treeCoefficient N) := by
  have h : treeCoefficient N = WP.V5.BC.treeCoefficient N :=
    funext fun θ => (actual_treeCoefficient_dictionary N θ).symm
  rw [h]
  exact WP.V5.BC.measurable_treeCoefficient N

private theorem unnormalizedHeadDensity_measurable (N : ℕ) : Measurable (unnormalizedHeadDensity N) := by
  classical
  unfold unnormalizedHeadDensity
  apply Measurable.ite measurableSet_validHead ?_ measurable_const
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_treeCoefficient_native j).comp measurable_fst).mul
      ((measurable_treeCoefficient_native (N-j)).comp measurable_snd)

/-- Exact normalized density of the first pair of outgoing angles. -/
def openingHeadDensity (N : ℕ) (p : Pair) : ℝ≥0∞ :=
  (treeCoefficient N 0)⁻¹ * unnormalizedHeadDensity N p

theorem openingHeadDensity_measurable (N : ℕ) : Measurable (openingHeadDensity N) :=
  measurable_const.mul (unnormalizedHeadDensity_measurable N)

theorem openingHeadDensity_apply (N : ℕ) (p : Pair) :
    openingHeadDensity N p =
      if 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        (treeCoefficient N 0)⁻¹ *
          (∑ j ∈ Finset.range (N+1), treeCoefficient j p.1 * treeCoefficient (N-j) p.2)
      else 0 := by
  classical
  unfold openingHeadDensity unnormalizedHeadDensity validHead
  split_ifs <;> simp

/-- The density is on the literal first-angle readout of the fixed-size
sphere cells. There is no assumed distribution or independence. -/
theorem original_opening_head_angle_law (N : ℕ) (hN : 2 ≤ N) :
    (fixedSizeTreeMeasure 0 N).map openingHeadAngles =
      (volume : Measure Pair).withDensity (openingHeadDensity N) := by
  classical
  ext B hB
  have hPre := openingHeadAngles_measurable hB
  rw [Measure.map_apply openingHeadAngles_measurable hB, fixedSizeTreeMeasure,
    Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hPre,withDensity_apply _ hB]
  unfold openingHeadDensity
  rw [lintegral_const_mul _ (unnormalizedHeadDensity_measurable N)]
  congr 1
  rw [actual_shape_tsum_split]
  have h₁ : (BinaryTree.nil : Shape).numLeaves ≠ N := by simpa only [BinaryTree.numLeaves] using
    (show 1 ≠ N by omega)
  rw [ite_eq_right h₁]
  simp only [Measure.coe_zero, Pi.zero_apply, zero_add]
  have hTerm (l r : Shape) :
      (if (BinaryTree.node () l r).numLeaves = N then
        (cellMeasure 0 (.node () l r)).map (Sigma.mk (.node () l r)) else 0)
          (openingHeadAngles ⁻¹' B) =
      ∫⁻ p in B, if l.numLeaves+r.numLeaves = N then
        if validHead p then cellMeasure p.1 l univ * cellMeasure p.2 r univ else 0 else 0 := by
    simp only [BinaryTree.numLeaves]
    split_ifs with hSum
    · rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion _) hPre]
      have hFirst : Measurable (firstAngles l r) :=
        openingHeadAngles_measurable.comp (WP.V5.BC.measurable_sigma_inclusion _)
      have hCell := original_branch_head_lintegral l r hB
      rw [Measure.map_apply hFirst hB] at hCell
      exact hCell
    · simp
  simp_rw [hTerm]
  have hMeas (l r : Shape) : Measurable (fun p : Pair =>
      if l.numLeaves+r.numLeaves = N then
        if validHead p then cellMeasure p.1 l univ*cellMeasure p.2 r univ else 0 else 0) := by
    split_ifs
    · apply Measurable.ite measurableSet_validHead _ measurable_const
      simp only [← actual_cellMeasure_dictionary]
      exact ((WP.V5.BC.measurable_cellMass l).comp measurable_fst).mul
        ((WP.V5.BC.measurable_cellMass r).comp measurable_snd)
    · exact measurable_const
  simp_rw [← lintegral_tsum (fun r => (hMeas _ r).aemeasurable)]
  rw [← lintegral_tsum (fun l => (Measurable.tsum (hMeas l)).aemeasurable)]
  apply lintegral_congr
  intro p
  unfold unnormalizedHeadDensity
  by_cases hp : validHead p
  · simp only [ite_eq_left hp]
    exact original_head_child_sizes_eq N p
  · simp only [ite_eq_right hp,ite_self,tsum_zero]

end WP.V5.Brownian.BC.OpeningHead
