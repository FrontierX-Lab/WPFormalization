import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLeafGap
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.FilteredCellConvolution
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSizeConditioning
import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.AngleMonotonicity

/-! Weighted probability of a one-sided run on the original critical
finite trees, used to estimate intervals missing all physical leaf turns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC
open Common CoefficientRoot
open WP.V5.BC (Angle)

/-- The one-sided length depends only on the original finite shape. -/
def extremeBranchOfShape (b : Bool) (s : Shape) : ℕ :=
  extremeBranchLength b (s.map (fun _ => ((0:ℝ),(0:ℝ))))

@[simp] theorem extremeBranchOfShape_nil (b : Bool) : extremeBranchOfShape b .nil = 0 := rfl

@[simp] theorem extremeBranchOfShape_node (b : Bool) (l r : Shape) :
    extremeBranchOfShape b (.node () l r) = extremeBranchOfShape b (if b then r else l)+1 := by
  cases b <;> rfl

/-- The one-sided run on the same decoded angular object has this exact
shape readout. No change of random tree is used. -/
theorem extremeBranchLength_decode (b : Bool) (s : Shape) (x : Coordinates s) :
    extremeBranchLength b (decode s x) = extremeBranchOfShape b s := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    cases b <;> simp [decode,extremeBranchLength,extremeBranchOfShape_node,hl,hr]

private def extremeRunMass (q : ℝ≥0∞) (b : Bool) (k : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  weightedShapeFamily q (fun s => k ≤ extremeBranchOfShape b s) θ

private theorem weightedShapeFamily_true (q : ℝ≥0∞) (θ : ℝ) :
    weightedShapeFamily q (fun _ => True) θ = weightedActualCells q θ := by
  simp [weightedShapeFamily,weightedActualCells]

private theorem extremeRunMass_zero (q : ℝ≥0∞) (b : Bool) (θ : ℝ) :
    extremeRunMass q b 0 θ = weightedActualCells q θ := by
  simp [extremeRunMass,weightedShapeFamily,weightedActualCells]

private theorem extremeRunMass_succ (q : ℝ≥0∞) (b : Bool) (k : ℕ) (θ : ℝ)
    (hθ : 0 ≤ θ ∧ θ < Real.pi) :
    extremeRunMass q b (k+1) θ = ∫⁻ p : Angle,
      if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        if b then weightedActualCells q p.1 * extremeRunMass q b k p.2
          else extremeRunMass q b k p.1 * weightedActualCells q p.2
      else 0 := by
  unfold extremeRunMass weightedShapeFamily
  rw [actual_shape_tsum_split]
  have hNil : ¬ k+1 ≤ 0 := by omega
  simp only [extremeBranchOfShape_nil,hNil,ite_false,zero_add,extremeBranchOfShape_node,
    Nat.succ_le_succ_iff]
  cases b
  · simpa only [Bool.false_eq_true,ite_false,ite_true,and_true,weightedShapeFamily,weightedActualCells] using
      actual_branch_weight_of_shape_families q θ hθ (fun s => k ≤ extremeBranchOfShape false s)
        (fun _ => True)
  · simpa only [ite_true,true_and,weightedShapeFamily,weightedActualCells] using
      actual_branch_weight_of_shape_families q θ hθ (fun _ => True)
        (fun s => k ≤ extremeBranchOfShape true s)

/-- The conditioned measure of the actual extreme path event is its
weighted angular shape mass divided by the original normalizer. -/
theorem criticalTreeMeasure_extreme_branch (b : Bool) (k : ℕ) (θ : ℝ) :
    criticalTreeMeasure θ {t : FiniteTree | k ≤ extremeBranchLength b (decode t.1 t.2)} =
      (ENNReal.ofReal (Fcrit θ))⁻¹ * extremeRunMass (ENNReal.ofReal xiCrit) b k θ := by
  let A : Set FiniteTree := {t | k ≤ extremeBranchLength b (decode t.1 t.2)}
  have hA : MeasurableSet A := by
    have hRead : Measurable (fun t : FiniteTree => extremeBranchLength b (decode t.1 t.2)) :=
      WP.V5.BC.measurable_sigma_sections _ (fun s => by
        simp only [extremeBranchLength_decode]
        change Measurable (fun _ : Coordinates s => extremeBranchOfShape b s)
        exact measurable_const)
    exact measurableSet_le measurable_const hRead
  change criticalTreeMeasure θ A = _
  rw [criticalTreeMeasure,Measure.smul_apply,
    Measure.sum_apply _ hA,smul_eq_mul,extremeRunMass,weightedShapeFamily]
  congr 1
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hA]
  by_cases h : k ≤ extremeBranchOfShape b s
  · have he : Sigma.mk s ⁻¹' A = univ := by ext x; simp [A,extremeBranchLength_decode,h]
    simp [he,h,actual_cellMeasure_dictionary]
  · have he : Sigma.mk s ⁻¹' A = ∅ := by ext x; simp [A,extremeBranchLength_decode,h]
    simp [he,h]

private abbrev criticalWeight := ENNReal.ofReal xiCrit

private theorem criticalWeight_eq_total (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    weightedActualCells criticalWeight θ = ENNReal.ofReal (Fcrit θ) := by
  rw [← actual_treeSeries_dictionary]
  exact CriticalNormalization.actual_critical_series_identification θ hθ

private theorem critical_total_le_root (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) : Fcrit θ ≤ Fcrit 0 := by
  let h₀ : (0:ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl,Real.pi_pos⟩
  have hp := criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩
  have hp₀ := criticalF_native_pos 0 ⟨h₀.1,h₀.2.le⟩
  have hle : weightedActualCells criticalWeight θ ≤ weightedActualCells criticalWeight 0 := by
    rw [← actual_treeSeries_dictionary, ← actual_treeSeries_dictionary]
    unfold treeSeries
    exact ENNReal.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
      (CompactCoefficient.treeCoefficient_incoming_le n 0 θ le_rfl hθ.1) bot_le)
  rw [criticalWeight_eq_total θ hθ,criticalWeight_eq_total 0 h₀] at hle
  simpa only [ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal hp₀.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private def runRetention : ℝ := 1-xiCrit/Fcrit 0

private theorem runRetention_nonneg : 0 ≤ runRetention := by
  have h₀ : (0:ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl,Real.pi_pos⟩
  have hF := criticalF_native_pos 0 ⟨h₀.1,h₀.2.le⟩
  have hw : criticalWeight ≤ weightedActualCells criticalWeight 0 := by
    rw [weightedActualCells_equation criticalWeight 0 h₀]
    exact le_self_add
  rw [criticalWeight_eq_total 0 h₀] at hw
  have hXi : xiCrit ≤ Fcrit 0 := by
    simpa only [criticalWeight,ENNReal.toReal_ofReal criticalXi_native_pos.le,ENNReal.toReal_ofReal hF.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
  exact sub_nonneg.mpr ((div_le_iff₀ hF).mpr (by simpa using hXi))

private def firstBranchWeight (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
    weightedActualCells criticalWeight p.1 * weightedActualCells criticalWeight p.2 else 0

private theorem firstBranchWeight_le_retention (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    firstBranchWeight θ ≤ ENNReal.ofReal runRetention * weightedActualCells criticalWeight θ := by
  let h₀ : (0:ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl,Real.pi_pos⟩
  have hF := criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩
  have hF₀ := criticalF_native_pos 0 ⟨h₀.1,h₀.2.le⟩
  have heq : weightedActualCells criticalWeight θ = criticalWeight+firstBranchWeight θ :=
    weightedActualCells_equation criticalWeight θ hθ
  have hW : weightedActualCells criticalWeight θ ≠ ∞ := by rw [criticalWeight_eq_total θ hθ]; simp
  have hB : firstBranchWeight θ ≠ ∞ := by
    apply ne_top_of_le_ne_top hW
    rw [heq]
    exact le_add_self
  have hProd : ENNReal.ofReal runRetention * weightedActualCells criticalWeight θ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have eqReal := congrArg ENNReal.toReal heq
  rw [criticalWeight_eq_total θ hθ,ENNReal.toReal_ofReal hF.le,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hB,show criticalWeight.toReal = xiCrit from
      ENNReal.toReal_ofReal criticalXi_native_pos.le] at eqReal
  apply (ENNReal.toReal_le_toReal hB hProd).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal runRetention_nonneg,
    criticalWeight_eq_total θ hθ,ENNReal.toReal_ofReal hF.le]
  have hFrac : (xiCrit/Fcrit 0)*Fcrit θ ≤ xiCrit := by
    calc
      _ ≤ (xiCrit/Fcrit 0)*Fcrit 0 := mul_le_mul_of_nonneg_left
        (critical_total_le_root θ hθ) (div_nonneg criticalXi_native_pos.le hF₀.le)
      _ = _ := div_mul_cancel₀ _ hF₀.ne'
  dsimp [runRetention]
  nlinarith only [eqReal,hFrac]

private theorem original_extremeRunMass_le (b : Bool) (k : ℕ) (θ : ℝ) :
    extremeRunMass criticalWeight b k θ ≤ (ENNReal.ofReal runRetention)^k * weightedActualCells criticalWeight θ := by
  let r := ENNReal.ofReal runRetention
  induction k generalizing θ with
  | zero => simp [extremeRunMass_zero]
  | succ k ih =>
    by_cases hθ : θ ∈ Ico 0 Real.pi
    · let S (p : Angle) := if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        weightedActualCells criticalWeight p.1 * weightedActualCells criticalWeight p.2 else 0
      have hM : Measurable S := by
        dsimp [S]
        exact Measurable.ite ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
          (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
          (((weightedActualCells_measurable _).comp measurable_fst).mul
            ((weightedActualCells_measurable _).comp measurable_snd)) measurable_const
      calc
        extremeRunMass criticalWeight b (k+1) θ ≤ ∫⁻ p : Angle, r^k*S p := by
          rw [extremeRunMass_succ criticalWeight b k θ hθ]
          apply lintegral_mono
          intro p
          by_cases hp : θ < p.1+p.2 ∧ p.1+p.2 < Real.pi
          · cases b with
            | true =>
              simp [S,hp]
              calc
                weightedActualCells criticalWeight p.1 * extremeRunMass criticalWeight true k p.2 ≤
                    weightedActualCells criticalWeight p.1*(r^k*weightedActualCells criticalWeight p.2) :=
                  mul_le_mul_of_nonneg_left (ih p.2) bot_le
                _ = r^k*(weightedActualCells criticalWeight p.1*weightedActualCells criticalWeight p.2) := by
                  ac_rfl
            | false =>
              simp [S,hp]
              calc
                extremeRunMass criticalWeight false k p.1 * weightedActualCells criticalWeight p.2 ≤
                    (r^k*weightedActualCells criticalWeight p.1)*weightedActualCells criticalWeight p.2 :=
                  mul_le_mul_of_nonneg_right (ih p.1) bot_le
                _ = r^k*(weightedActualCells criticalWeight p.1*weightedActualCells criticalWeight p.2) :=
                  mul_assoc _ _ _
          · simp [S,hp]
        _ = r^k * firstBranchWeight θ := lintegral_const_mul _ hM
        _ ≤ r^k * (r * weightedActualCells criticalWeight θ) :=
          mul_le_mul_of_nonneg_left (firstBranchWeight_le_retention θ hθ) bot_le
        _ = _ := by rw [←mul_assoc,←pow_succ]
    · have hCell (s : Shape) : WP.V5.BC.cellMeasure θ s univ = 0 := by
        rw [WP.V5.BC.cellMeasure,Measure.restrict_apply_univ]
        have hEmpty : {x : WP.V5.BC.Coordinates s | WP.V5.BC.Admissible θ s x} = ∅ := by
          ext x
          simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
          intro hx
          cases s with
          | nil => exact hθ hx
          | node val l v => cases val; exact hθ ⟨hx.1,hx.2.1⟩
        rw [hEmpty,measure_empty]
      simp [extremeRunMass,weightedShapeFamily,hCell]

/-- Following one extreme child in the original critical finite-angle
law has a uniform geometric tail. Its retention factor uses the exact
single-leaf mass and the original root normalization. -/
theorem criticalTreeMeasure_extreme_branch_tail :
    ∃ ρ : ℝ≥0∞, ρ < 1 ∧ ∀ θ ∈ Ico 0 Real.pi, ∀ (b : Bool) (k : ℕ),
      criticalTreeMeasure θ {t : FiniteTree | k ≤ extremeBranchLength b (decode t.1 t.2)} ≤ ρ^k := by
  let r := ENNReal.ofReal runRetention
  have hF₀ := criticalF_native_pos 0 ⟨le_rfl,Real.pi_pos.le⟩
  have hr : r < 1 := by
    rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr
      (sub_lt_self _ (div_pos criticalXi_native_pos hF₀))
  refine ⟨r,hr,?_⟩
  intro θ hθ b k
  have hF := criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩
  rw [criticalTreeMeasure_extreme_branch,←criticalWeight_eq_total θ hθ]
  let W := weightedActualCells criticalWeight θ
  calc
    _ ≤ W⁻¹ * (r^k*W) := mul_le_mul_of_nonneg_left (original_extremeRunMass_le b k θ) bot_le
    _ = r^k * (W⁻¹*W) := by ac_rfl
    _ = _ := by
      dsimp only [W]
      rw [criticalWeight_eq_total θ hθ,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hF).ne'
        ENNReal.ofReal_ne_top,mul_one]

end WP.V5.Brownian.BC
