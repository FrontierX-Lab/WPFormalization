import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourMeasuredRank

/-! On the actual critical law, the density of a small angle at a
specified original cubic root is uniformly bounded. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open MeasureTheory Set
open scoped ENNReal Classical

namespace WP.V5.Brownian.BC
open CoefficientRoot
open WP.V5.BC (Angle splitBranch)

private def smallCubicAngle (ε : ℝ) : Set Angle :=
  {p | p.1 ≤ ε ∨ p.2 ≤ ε ∨ Real.pi-(p.1+p.2) ≤ ε}

private theorem measurableSet_smallCubicAngle (ε : ℝ) : MeasurableSet (smallCubicAngle ε) :=
  (measurableSet_le measurable_fst measurable_const).union
    ((measurableSet_le measurable_snd measurable_const).union
      (measurableSet_le (measurable_const.sub (measurable_fst.add measurable_snd)) measurable_const))

/-- The angular section tests the three original cubic corner angles.
A folded leaf contains no such corner. -/
def originalSmallAngleRoot (ε : ℝ) : (s : Shape) → Set (Coordinates s)
  | .nil => ∅
  | .node () l r => firstAngles l r ⁻¹' smallCubicAngle ε

theorem measurableSet_originalSmallAngleRoot (ε : ℝ) (s : Shape) :
    MeasurableSet (originalSmallAngleRoot ε s) := by
  cases s with
  | nil => exact MeasurableSet.empty
  | node u l r =>
    cases u
    exact (measurableSet_smallCubicAngle ε).preimage (splitBranch l r).measurable.fst

private def smallAngleSupported (ε : ℝ) : Set Angle :=
  {p | p.1 ∈ Icc (0:ℝ) Real.pi ∧ p.2 ∈ Icc (0:ℝ) Real.pi ∧
       p.1+p.2 ≤ Real.pi ∧ p ∈ smallCubicAngle ε}

private theorem measurableSet_smallAngleSupported (ε : ℝ) :
    MeasurableSet (smallAngleSupported ε) :=
  (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_le (measurable_fst.add measurable_snd) measurable_const).inter
        (measurableSet_smallCubicAngle ε)))

private theorem smallAngleSupported_volume (ε : ℝ) :
    volume (smallAngleSupported ε) ≤ ENNReal.ofReal (3*Real.pi)*ENNReal.ofReal ε := by
  let A : Set Angle := Icc (0:ℝ) ε ×ˢ Icc (0:ℝ) Real.pi
  let B : Set Angle := Icc (0:ℝ) Real.pi ×ˢ Icc (0:ℝ) ε
  let C : Set Angle :=
    {p | p.1 ∈ Icc (0:ℝ) Real.pi ∧ Real.pi-ε-p.1 ≤ p.2 ∧ p.2 ≤ Real.pi-p.1}
  have hC : MeasurableSet C := (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le (measurable_const.sub measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub measurable_fst)))
  have hSub : smallAngleSupported ε ⊆ A ∪ (B ∪ C) := by
    rintro p ⟨ha,hb,hSum,hBad⟩
    rcases hBad with h | h | h
    · exact Or.inl ⟨⟨ha.1,h⟩,hb⟩
    · exact Or.inr (Or.inl ⟨ha,⟨hb.1,h⟩⟩)
    · exact Or.inr (Or.inr ⟨ha,by linarith only [h],by linarith only [hSum]⟩)
  have hA : volume A = ENNReal.ofReal ε*ENNReal.ofReal Real.pi := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Icc 0 ε ×ˢ Icc 0 Real.pi) = _
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,sub_zero,sub_zero]
  have hB : volume B = ENNReal.ofReal Real.pi*ENNReal.ofReal ε := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (Icc 0 Real.pi ×ˢ Icc 0 ε) = _
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,sub_zero,sub_zero]
  have hSection (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' C) =
      (Icc (0:ℝ) Real.pi).indicator (fun _ => ENNReal.ofReal ε) x := by
    by_cases hx : x ∈ Icc (0:ℝ) Real.pi
    · have hE : Prod.mk x ⁻¹' C = Icc (Real.pi-ε-x) (Real.pi-x) := by
        ext y
        exact ⟨fun h => h.2, fun h => ⟨hx,h⟩⟩
      rw [hE,Real.volume_Icc,indicator_of_mem hx]
      congr 1
      ring
    · have hE : Prod.mk x ⁻¹' C = (∅ : Set ℝ) := by
        ext y
        exact ⟨fun h => (hx h.1).elim, fun h => h.elim⟩
      rw [hE,measure_empty,indicator_of_notMem hx]
  have hVolC : volume C = ENNReal.ofReal ε*ENNReal.ofReal Real.pi := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) C = _
    rw [Measure.prod_apply hC]
    simp_rw [hSection]
    rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  calc
    _ ≤ volume A + (volume B+volume C) :=
      (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    _ = _ := by
      rw [hA,hB,hVolC,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
      norm_num [mul_assoc]
      ring

private abbrev criticalWeight := ENNReal.ofReal xiCrit

private theorem weightedActualCells_le_root_total (θ : ℝ) (hθ : 0 ≤ θ) :
    weightedActualCells criticalWeight θ ≤ weightedActualCells criticalWeight 0 := by
  rw [←actual_treeSeries_dictionary,←actual_treeSeries_dictionary]
  exact ENNReal.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
    (actual_treeCoefficient_incoming_le n 0 θ le_rfl hθ) bot_le)

private theorem originalSmallAngleRoot_mass_eq (ε θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    weightedCellFamily criticalWeight (originalSmallAngleRoot ε) θ =
      ∫⁻ p : Angle, if p ∈ smallCubicAngle ε ∧ θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedActualCells criticalWeight p.1*weightedActualCells criticalWeight p.2 else 0 := by
  have hB := actual_branch_weight_of_cell_families criticalWeight θ hθ
    (smallCubicAngle ε) (fun _ => univ) (fun _ => univ) (measurableSet_smallCubicAngle ε)
    (fun _ => MeasurableSet.univ) (fun _ => MeasurableSet.univ)
  simp only [weightedCellFamily_univ] at hB
  rw [weightedCellFamily,actual_shape_tsum_split]
  simp only [originalSmallAngleRoot,measure_empty,mul_zero,zero_add]
  rw [←hB]
  apply tsum_congr
  intro l
  apply tsum_congr
  intro r
  have he : originalSmallAngleRoot ε (.node () l r) =
      (splitBranch l r) ⁻¹' (smallCubicAngle ε ×ˢ (univ : Set (Coordinates l)) ×ˢ
        (univ : Set (Coordinates r))) := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, and_true, WP.V5.BC.splitBranch_apply,
      originalSmallAngleRoot]
    rfl
  change _ * WP.V5.BC.cellMeasure θ (.node () l r) (originalSmallAngleRoot ε (.node () l r)) = _
  rw [he]

/-- A common constant controls the original critical root angle law at
every incoming angle. Its left side is the exact weighted source law. -/
theorem weighted_originalSmallAngleRoot_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε : ℝ, ∀ θ ∈ Ico 0 Real.pi,
      weightedCellFamily criticalWeight (originalSmallAngleRoot ε) θ ≤
        (C*ENNReal.ofReal ε)*weightedActualCells criticalWeight θ := by
  let D := weightedActualCells criticalWeight 0
  let K := D*D*ENNReal.ofReal (3*Real.pi)
  have hDF : D = ENNReal.ofReal (Fcrit 0) := by
    dsimp only [D]
    rw [←actual_treeSeries_dictionary]
    exact CriticalNormalization.actual_critical_series_identification 0 ⟨le_rfl,Real.pi_pos⟩
  have hD : D ≠ ∞ := by rw [hDF]; exact ENNReal.ofReal_ne_top
  have hK : K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hD) ENNReal.ofReal_ne_top
  have hXi : (0:ℝ≥0∞) < criticalWeight := ENNReal.ofReal_pos.mpr criticalXi_native_pos
  let C := K*criticalWeight⁻¹
  refine ⟨C,ENNReal.mul_ne_top hK (ENNReal.inv_ne_top.mpr hXi.ne'),?_⟩
  intro ε θ hθ
  let A := smallAngleSupported ε
  have hDom (p : Angle) :
      (if p ∈ smallCubicAngle ε ∧ θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedActualCells criticalWeight p.1*weightedActualCells criticalWeight p.2 else 0) ≤
        A.indicator (fun _ => D*D) p := by
    by_cases h : p ∈ smallCubicAngle ε ∧ θ < p.1+p.2 ∧ p.1+p.2 < Real.pi
    · by_cases h₁ : p.1 ∈ Ico (0:ℝ) Real.pi
      · by_cases h₂ : p.2 ∈ Ico (0:ℝ) Real.pi
        · have hpA : p ∈ A := ⟨⟨h₁.1,h₁.2.le⟩,⟨h₂.1,h₂.2.le⟩,h.2.2.le,h.1⟩
          rw [ite_eq_left h,indicator_of_mem hpA]
          exact mul_le_mul' (weightedActualCells_le_root_total _ h₁.1) (weightedActualCells_le_root_total _ h₂.1)
        · simp [h,actual_weightedCells_zero_outside_incoming _ _ h₂]
      · simp [h,actual_weightedCells_zero_outside_incoming _ _ h₁]
    · simp [h]
  have hLow : criticalWeight ≤ weightedActualCells criticalWeight θ := by
    rw [weightedActualCells_equation criticalWeight θ hθ]
    exact le_self_add
  rw [originalSmallAngleRoot_mass_eq ε θ hθ]
  calc
    _ ≤ ∫⁻ p : Angle, A.indicator (fun _ => D*D) p := lintegral_mono hDom
    _ = D*D*volume A := by
      rw [lintegral_indicator (measurableSet_smallAngleSupported _),lintegral_const,Measure.restrict_apply_univ]
    _ ≤ K*ENNReal.ofReal ε := by
      rw [show K*ENNReal.ofReal ε = (D*D)*(ENNReal.ofReal (3*Real.pi)*ENNReal.ofReal ε) from mul_assoc ..]
      exact mul_le_mul_of_nonneg_left (smallAngleSupported_volume ε) bot_le
    _ = (C*ENNReal.ofReal ε)*criticalWeight := by
      have hCancel := ENNReal.inv_mul_cancel hXi.ne' ENNReal.ofReal_ne_top
      calc
        _ = (K*ENNReal.ofReal ε)*(criticalWeight⁻¹*criticalWeight) := by rw [hCancel,mul_one]
        _ = _ := by dsimp only [C]; ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hLow bot_le

end WP.V5.Brownian.BC
