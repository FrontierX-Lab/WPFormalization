import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedRealBounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCellRealBounds

/-! The explicit critical Bessel angular model is a positive fixed point
of the original tree equation. Every finite collection of literal angle
cells has total weight bounded by that model. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP
open WP.V5.BC (criticalZ criticalZ_pos)

private def partialCellWeight (n : ℕ) (q : ℝ≥0∞) (a : ℝ) (s : WP.V5.BC.Shape) : ℝ≥0∞ :=
  if s.numNodes < n then q^s.numLeaves * WP.V5.BC.cellMeasure a s univ else 0

private def partialCellSum (n : ℕ) (q : ℝ≥0∞) (a : ℝ) : ℝ≥0∞ :=
  ∑' s, partialCellWeight n q a s

private theorem measurable_partialCellWeight (n : ℕ) (q : ℝ≥0∞) (s : WP.V5.BC.Shape) :
    Measurable (fun a => partialCellWeight n q a s) := by
  classical
  by_cases h : s.numNodes < n
  · simpa only [partialCellWeight,ite_eq_left h,Pi.mul_def] using
      measurable_const.mul (WP.V5.BC.measurable_cellMass s)
  · simp only [partialCellWeight,ite_eq_right h]
    exact measurable_const

private def partialCellBranch (n : ℕ) (q : ℝ≥0∞) (θ : ℝ) (p : ℝ × ℝ)
    (l r : WP.V5.BC.Shape) : ℝ≥0∞ :=
  if θ < p.1 + p.2 ∧ p.1 + p.2 < Real.pi then
    partialCellWeight n q p.1 l * partialCellWeight n q p.2 r else 0

private theorem measurable_partialCellBranch (n : ℕ) (q : ℝ≥0∞) (θ : ℝ) (l r : WP.V5.BC.Shape) :
    Measurable (fun p => partialCellBranch n q θ p l r) := by
  unfold partialCellBranch
  exact Measurable.ite
    ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
    (((measurable_partialCellWeight n q l).comp measurable_fst).mul
      ((measurable_partialCellWeight n q r).comp measurable_snd))
    measurable_const

private theorem partialCellSum_succ_le (n : ℕ) (q : ℝ≥0∞) (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    partialCellSum (n+1) q θ ≤ q +
      ∫⁻ p : ℝ × ℝ, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        partialCellSum n q p.1 * partialCellSum n q p.2 else 0 := by
  classical
  unfold partialCellSum
  rw [actual_shape_tsum_split]
  have hNil : partialCellWeight (n+1) q θ .nil = q := by
    simp only [partialCellWeight,BinaryTree.numNodes,Nat.zero_lt_succ,↓reduceIte,
      BinaryTree.numLeaves,pow_one,actual_nil_cell_mass θ hθ,mul_one]
  rw [hNil]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑' l : WP.V5.BC.Shape, ∑' r : WP.V5.BC.Shape, ∫⁻ p, partialCellBranch n q θ p l r := by
      apply ENNReal.tsum_le_tsum
      intro l
      apply ENNReal.tsum_le_tsum
      intro r
      by_cases h : (BinaryTree.node () l r).numNodes < n + 1
      · have hl : l.numNodes < n := by
          simp only [BinaryTree.numNodes] at h
          omega
        have hr : r.numNodes < n := by
          simp only [BinaryTree.numNodes] at h
          omega
        rw [partialCellWeight,ite_eq_left h,actual_branch_weight q θ hθ]
        simp only [partialCellBranch,partialCellWeight,ite_eq_left hl,ite_eq_left hr,le_refl]
      · rw [partialCellWeight,ite_eq_right h]
        exact zero_le
    _ = _ := by
      rw [←ENNReal.tsum_prod,←lintegral_tsum
        (fun a : WP.V5.BC.Shape × WP.V5.BC.Shape =>
          (measurable_partialCellBranch n q θ a.1 a.2).aemeasurable)]
      apply lintegral_congr
      intro p
      by_cases hp : θ < p.1 + p.2 ∧ p.1 + p.2 < Real.pi
      · simp only [partialCellBranch,ite_eq_left hp]
        rw [ENNReal.tsum_prod',← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro l
        exact ENNReal.tsum_mul_left (a := partialCellWeight n q p.1 l)
          (f := fun r : WP.V5.BC.Shape => partialCellWeight n q p.2 r)
      · simp [partialCellBranch,hp]

private def criticalAngularWeight (θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (angularRealModel criticalZ θ)

private theorem criticalAngularWeight_equation (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    criticalAngularWeight θ = ENNReal.ofReal xiCrit +
      ∫⁻ p : ℝ × ℝ, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        criticalAngularWeight p.1 * criticalAngularWeight p.2 else 0 := by
  classical
  let F := angularRealModel criticalZ
  let K := realKernel F θ
  have hDomain : criticalZ ∈ Icc 0 criticalZ := ⟨criticalZ_pos.le,le_rfl⟩
  have hFnn := angularRealModel_nonneg criticalZ hDomain
  have hK (p : ℝ × ℝ) : 0 ≤ K p := by
    change 0 ≤ realKernel F θ p
    unfold realKernel
    split_ifs
    · exact mul_nonneg (hFnn _) (hFnn _)
    · exact le_rfl
  have hInt : Integrable K := by
    have hBox : MeasurableSet angleBox := measurableSet_Icc.prod measurableSet_Icc
    have hBound := angularRealModel_bound criticalZ hDomain
    have hKbox := realKernel_integrable_box F (angularRealModel_measurable criticalZ) _ hBound θ
    have hEq : angleBox.indicator K = K := by
      funext p
      by_cases hp : p∈angleBox
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        exact (realKernel_zero_off_box F
          (fun a ha => indicator_of_notMem ha _) θ p hp).symm
    rw [←hEq,integrable_indicator_iff hBox]
    exact hKbox
  have hS : scaledInverseMap (criticalZ : ℂ) = (xiCrit : ℂ) := by
    rw [scaledInverseMap_critical,criticalXi_eq_native]
  have hEq := angularRealModel_equation criticalZ xiCrit θ hθ hS
  change F θ = xiCrit + ∫ p, K p at hEq
  change ENNReal.ofReal (F θ) = _
  rw [hEq,ENNReal.ofReal_add criticalXi_native_pos.le (integral_nonneg hK),
    ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hK)]
  congr 1
  apply lintegral_congr
  intro p
  unfold criticalAngularWeight K realKernel
  split_ifs
  · exact ENNReal.ofReal_mul (hFnn _)
  · exact ENNReal.ofReal_zero

private theorem partialCellSum_critical_le (n : ℕ) (θ : ℝ) :
    partialCellSum n (ENNReal.ofReal xiCrit) θ ≤ criticalAngularWeight θ := by
  classical
  induction n generalizing θ with
  | zero => simp [partialCellSum,partialCellWeight]
  | succ n ih =>
    by_cases hθ : θ ∈ Ico 0 Real.pi
    · refine (partialCellSum_succ_le n _ θ hθ).trans ?_
      rw [criticalAngularWeight_equation θ hθ]
      apply add_le_add le_rfl
      apply lintegral_mono
      intro p
      dsimp only
      split_ifs
      · exact mul_le_mul' (ih _) (ih _)
      · exact le_rfl
    · have h0 (s : WP.V5.BC.Shape) : WP.V5.BC.cellMeasure θ s = 0 :=
        (actual_cellMeasure_dictionary θ s).trans (native_cellMeasure_invalid θ hθ s)
      unfold partialCellSum partialCellWeight
      simp only [h0,Measure.coe_zero,Pi.zero_apply,mul_zero,ite_self,tsum_zero,zero_le]

/-- An exact Bessel fixed point bounds every finite collection of literal
critical angle cells and hence the full nonnegative critical series. -/
theorem actual_critical_treeSeries_le_fixed_point (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    treeSeries xiCrit θ ≤ ENNReal.ofReal (Fcrit θ) := by
  classical
  have hEq : criticalAngularWeight θ = ENNReal.ofReal (Fcrit θ) := by
    rw [criticalAngularWeight,angularRealModel,Set.indicator_of_mem hθ,markedReal,
      markedEntire_critical,Complex.ofReal_re,criticalF_eq_native]
  rw [actual_treeSeries_dictionary,weightedActualCells,←hEq,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let n := S.sup BinaryTree.numNodes + 1
  calc
    _ = ∑ s ∈ S, partialCellWeight n (ENNReal.ofReal xiCrit) θ s := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [partialCellWeight,ite_eq_left]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) hs)
    _ ≤ partialCellSum n (ENNReal.ofReal xiCrit) θ := ENNReal.sum_le_tsum _
    _ ≤ _ := partialCellSum_critical_le n θ

end WP.V5.Brownian.BC.CoefficientRoot
