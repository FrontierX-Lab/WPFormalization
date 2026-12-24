import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellSeriesEquation

/-! The actual first-cubic angular law with both children restricted to
families of original finite shapes. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.CoefficientRoot
open WP.V5.BC (Angle measurable_cellMass)

/-- The weighted mass on an original family of finite shapes. -/
def weightedShapeFamily (q : ℝ≥0∞) (P : WP.V5.BC.Shape → Prop) [DecidablePred P] (θ : ℝ) : ℝ≥0∞ :=
  ∑' s, if P s then q^s.numLeaves*WP.V5.BC.cellMeasure θ s univ else 0

theorem measurable_weightedShapeFamily (q : ℝ≥0∞) (P : WP.V5.BC.Shape → Prop) [DecidablePred P] :
    Measurable (weightedShapeFamily q P) := by
  unfold weightedShapeFamily
  apply Measurable.tsum
  intro s
  by_cases h : P s
  · simp only [h,ite_true]
    exact measurable_const.mul (measurable_cellMass s)
  · simp only [h,ite_false]
    exact measurable_const

/-- The actual weighted angular integral factors on the two sets of
allowed child shapes, with its original root angle constraint. -/
theorem actual_branch_weight_of_shape_families (q : ℝ≥0∞) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ < Real.pi)
    (P Q : WP.V5.BC.Shape → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑' l : WP.V5.BC.Shape, ∑' r : WP.V5.BC.Shape, if P l ∧ Q r then
      q^(BinaryTree.node () l r).numLeaves*WP.V5.BC.cellMeasure θ (.node () l r) univ else 0) =
    ∫⁻ p : Angle, if θ < p.1+p.2 ∧ p.1+p.2 < Real.pi then
      weightedShapeFamily q P p.1*weightedShapeFamily q Q p.2 else 0 := by
  let L (l : WP.V5.BC.Shape) (a : ℝ) := if P l then q^l.numLeaves*WP.V5.BC.cellMeasure a l univ else 0
  let R (r : WP.V5.BC.Shape) (b : ℝ) := if Q r then q^r.numLeaves*WP.V5.BC.cellMeasure b r univ else 0
  let C (p : Angle) := θ < p.1+p.2 ∧ p.1+p.2 < Real.pi
  let I (l r : WP.V5.BC.Shape) (p : Angle) : ℝ≥0∞ := if C p then L l p.1 * R r p.2 else 0
  have hC : MeasurableSet {p : Angle | C p} :=
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  have hL (l : WP.V5.BC.Shape) : Measurable (L l) := by
    by_cases h : P l
    · simp only [L,h,ite_true]
      exact measurable_const.mul (measurable_cellMass l)
    · simp [L,h,measurable_const]
  have hR (r : WP.V5.BC.Shape) : Measurable (R r) := by
    by_cases h : Q r
    · simp only [R,h,ite_true]
      exact measurable_const.mul (measurable_cellMass r)
    · simp [R,h,measurable_const]
  have hI (l r : WP.V5.BC.Shape) : Measurable (I l r) :=
    Measurable.ite hC (((hL l).comp measurable_fst).mul ((hR r).comp measurable_snd)) measurable_const
  have hEq (l r : WP.V5.BC.Shape) : (if P l ∧ Q r then
      q^(BinaryTree.node () l r).numLeaves*WP.V5.BC.cellMeasure θ (.node () l r) univ else 0) =
        ∫⁻ p, I l r p := by
    rw [actual_branch_weight q θ hθ]
    by_cases hl : P l <;> by_cases hr : Q r <;> simp [L,R,I,C,hl,hr]
  simp_rw [hEq]
  rw [←ENNReal.tsum_prod,←lintegral_tsum (fun i : WP.V5.BC.Shape × WP.V5.BC.Shape => (hI i.1 i.2).aemeasurable)]
  apply lintegral_congr
  intro p
  rw [ENNReal.tsum_prod']
  change (∑' l : WP.V5.BC.Shape, ∑' r : WP.V5.BC.Shape, I l r p) =
    if C p then weightedShapeFamily q P p.1*weightedShapeFamily q Q p.2 else 0
  by_cases hp : C p
  · simp only [I,hp,ite_true]
    change (∑' l : WP.V5.BC.Shape, ∑' r : WP.V5.BC.Shape, L l p.1*R r p.2) =
      (∑' l, L l p.1) * ∑' r, R r p.2
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro l
    exact ENNReal.tsum_mul_left
  · simp only [I,hp,ite_false,tsum_zero]

end WP.V5.Brownian.BC.CoefficientRoot
