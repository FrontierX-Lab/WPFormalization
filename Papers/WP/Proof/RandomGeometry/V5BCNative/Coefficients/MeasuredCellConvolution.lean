import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.FilteredCellConvolution
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability

/-! Actual marked angular-cell mass with Borel tests on the parent and
on the two independent original child coordinate cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal Classical

namespace WP.V5.Brownian.BC.CoefficientRoot

open WP.V5.BC (Angle Shape Coordinates splitBranch branchDomain map_cellMeasure_splitBranch
  measurableSet_branchDomain)

private theorem measurable_actual_cell_apply (s : Shape) (A : Set (Coordinates s))
    (hA : MeasurableSet A) : Measurable (fun θ => WP.V5.BC.cellMeasure θ s A) := by
  simp_rw [actual_cellMeasure_dictionary]
  exact (Measure.measurable_coe hA).comp (Common.Followup.measurable_cellMeasure s)

/-- Exact first-cubic decomposition with a root-angle test and two
arbitrary Borel sections of the actual original child cells. -/
theorem actual_branch_cell_rectangle_apply (θ : ℝ) (hθ : 0 ≤ θ ∧ θ < Real.pi) (l r : Shape)
    (H : Set Angle) (A : Set (Coordinates l)) (B : Set (Coordinates r))
    (hH : MeasurableSet H) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    WP.V5.BC.cellMeasure θ (.node () l r) ((splitBranch l r) ⁻¹' (H ×ˢ A ×ˢ B)) =
      ∫⁻ p : Angle, if p ∈ H ∧ θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
        WP.V5.BC.cellMeasure p.1 l A * WP.V5.BC.cellMeasure p.2 r B else 0 := by
  classical
  let E := H ×ˢ A ×ˢ B
  have hE : MeasurableSet E := hH.prod (hA.prod hB)
  rw [←Measure.map_apply (splitBranch l r).measurable hE,map_cellMeasure_splitBranch,
    Measure.restrict_apply hE,Measure.prod_apply (hE.inter (measurableSet_branchDomain θ l r))]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ H ∧ θ < p.1+p.2 ∧ p.1+p.2 < Real.pi
  · have hSec : Prod.mk p ⁻¹' (E ∩ branchDomain θ l r) =
        (A ∩ {x : Coordinates l | WP.V5.BC.Admissible p.1 l x}) ×ˢ
          (B ∩ {x : Coordinates r | WP.V5.BC.Admissible p.2 r x}) := by
      ext z
      simp only [E,mem_preimage,mem_inter_iff,mem_prod,branchDomain,mem_ofPred_eq]
      tauto
    rw [hSec,Measure.prod_prod,ite_eq_left hp, WP.V5.BC.cellMeasure,WP.V5.BC.cellMeasure,
      Measure.restrict_apply hA,Measure.restrict_apply hB]
  · have he : Prod.mk p ⁻¹' (E ∩ branchDomain θ l r) = ∅ := by
      ext z
      simp only [E,mem_preimage,mem_inter_iff,mem_prod,branchDomain,mem_ofPred_eq,
        mem_empty_iff_false,iff_false]
      tauto
    rw [he,measure_empty,ite_eq_right hp]

/-- Weighted original angular-cell mass on one Borel section per
finite shape, with the same exact weight per leaf. -/
def weightedCellFamily (q : ℝ≥0∞) (A : (s : Shape) → Set (Coordinates s)) (θ : ℝ) : ℝ≥0∞ :=
  ∑' s : Shape, q^s.numLeaves * WP.V5.BC.cellMeasure θ s (A s)

theorem measurable_weightedCellFamily (q : ℝ≥0∞)
    (A : (s : Shape) → Set (Coordinates s)) (hA : ∀ s, MeasurableSet (A s)) :
    Measurable (weightedCellFamily q A) :=
  Measurable.tsum (fun s => measurable_const.mul (measurable_actual_cell_apply s _ (hA s)))

theorem weightedCellFamily_univ (q : ℝ≥0∞) (θ : ℝ) :
    weightedCellFamily q (fun _ => univ) θ = weightedActualCells q θ := rfl

/-- Summing actual rectangles gives the ordered first-cubic convolution
with the two original child section tests and the original root event. -/
theorem actual_branch_weight_of_cell_families (q : ℝ≥0∞) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ < Real.pi)
    (H : Set Angle) (A B : (s : Shape) → Set (Coordinates s))
    (hH : MeasurableSet H) (hA : ∀ s, MeasurableSet (A s)) (hB : ∀ s, MeasurableSet (B s)) :
    (∑' l : Shape, ∑' r : Shape, q^(BinaryTree.node () l r).numLeaves *
      WP.V5.BC.cellMeasure θ (.node () l r) ((splitBranch l r) ⁻¹' (H ×ˢ A l ×ˢ B r))) =
        ∫⁻ p : Angle, if p ∈ H ∧ θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
          weightedCellFamily q A p.1*weightedCellFamily q B p.2 else 0 := by
  classical
  let C (p : Angle) := p ∈ H ∧ θ < p.1+p.2 ∧ p.1+p.2 < Real.pi
  let S (l : Shape) (x : ℝ) := q^l.numLeaves*WP.V5.BC.cellMeasure x l (A l)
  let T (r : Shape) (x : ℝ) := q^r.numLeaves*WP.V5.BC.cellMeasure x r (B r)
  let I (l r : Shape) (p : Angle) := if C p then S l p.1 * T r p.2 else 0
  have hC : MeasurableSet {p : Angle | C p} := hH.inter
    ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hF (l r : Shape) : Measurable (fun p : Angle => if C p then
      WP.V5.BC.cellMeasure p.1 l (A l)*WP.V5.BC.cellMeasure p.2 r (B r) else 0) :=
    Measurable.ite hC (((measurable_actual_cell_apply l _ (hA l)).comp measurable_fst).mul
      ((measurable_actual_cell_apply r _ (hB r)).comp measurable_snd)) measurable_const
  have hI (l r : Shape) : Measurable (I l r) := Measurable.ite hC
    ((measurable_const.mul ((measurable_actual_cell_apply l _ (hA l)).comp measurable_fst)).mul
      (measurable_const.mul ((measurable_actual_cell_apply r _ (hB r)).comp measurable_snd)))
    measurable_const
  have he (l r : Shape) : q^(BinaryTree.node () l r).numLeaves *
      WP.V5.BC.cellMeasure θ (.node () l r) ((splitBranch l r) ⁻¹' (H ×ˢ A l ×ˢ B r)) =
        ∫⁻ p : Angle, I l r p := by
    rw [actual_branch_cell_rectangle_apply θ hθ l r H _ _ hH (hA l) (hB r),
      ←lintegral_const_mul _ (hF l r)]
    apply lintegral_congr
    intro p
    change q^(BinaryTree.node () l r).numLeaves *
      (if C p then WP.V5.BC.cellMeasure p.1 l (A l)*WP.V5.BC.cellMeasure p.2 r (B r) else 0) =
      I l r p
    by_cases h : C p
    · simp only [I,h,ite_true,S,T,BinaryTree.numLeaves,pow_add]
      ac_rfl
    · simp only [I,h,ite_false,mul_zero]
  simp_rw [he]
  rw [←ENNReal.tsum_prod,←lintegral_tsum (fun u : Shape × Shape => (hI u.1 u.2).aemeasurable)]
  apply lintegral_congr
  intro p
  rw [ENNReal.tsum_prod']
  change (∑' l : Shape, ∑' r : Shape, I l r p) = if C p then
      weightedCellFamily q A p.1*weightedCellFamily q B p.2 else 0
  by_cases h : C p
  · simp only [I,h,ite_true]
    change (∑' l : Shape, ∑' r : Shape, S l p.1 * T r p.2) = (∑' l, S l p.1) * ∑' r, T r p.2
    rw [←ENNReal.tsum_mul_right]
    exact tsum_congr (fun _ => ENNReal.tsum_mul_left)
  · simp only [I,h,ite_false,tsum_zero]

end WP.V5.Brownian.BC.CoefficientRoot
