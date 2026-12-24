import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellConvolution

/-! Literal weighted actual-cell sums and their first-cubic fixed-point equation.
All quantities are nonnegative extended integrals; Tonelli supplies the exact
identity before any convergence, probability or asymptotic assumption. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set
open WP.V5.BC
open scoped ENNReal

def shapeRootEquiv : WP.V5.BC.Shape ≃ Unit ⊕ (WP.V5.BC.Shape×WP.V5.BC.Shape) where
  toFun
    | .nil => .inl ()
    | .node () l r => .inr (l,r)
  invFun
    | .inl () => .nil
    | .inr (l,r) => .node () l r
  left_inv s := by cases s with | nil => rfl | node u l r => cases u; rfl
  right_inv s := by cases s with | inl u => cases u; rfl | inr p => cases p; rfl

lemma actual_shape_tsum_split (f:WP.V5.BC.Shape→ℝ≥0∞) :
    (∑' s,f s)=f .nil+∑' l,∑' r,f (.node () l r) := by
  rw [←shapeRootEquiv.symm.tsum_eq f,ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [shapeRootEquiv,Equiv.coe_fn_symm_mk]
  rw [tsum_fintype]
  simp only [Finset.univ_unique,Finset.sum_singleton]
  rw [ENNReal.tsum_prod']

lemma actual_nil_cell_mass (θ:ℝ) (hθ:0≤θ ∧ θ<Real.pi) :
    WP.V5.BC.cellMeasure θ .nil univ=1 := by
  rw [WP.V5.BC.cellMeasure,Measure.restrict_apply_univ]
  have hs : {x:WP.V5.BC.Coordinates .nil | WP.V5.BC.Admissible θ .nil x}=univ := by
    ext x
    exact iff_true_intro hθ
  rw [hs]
  change (Measure.pi (fun _:Fin 0=>(volume:Measure Angle))) univ=1
  simp

def weightedActualCells (q:ℝ≥0∞) (θ:ℝ) : ℝ≥0∞ :=
  ∑' s:WP.V5.BC.Shape, q^s.numLeaves*WP.V5.BC.cellMeasure θ s univ

lemma weightedActualCells_measurable (q:ℝ≥0∞) : Measurable (weightedActualCells q) := by
  unfold weightedActualCells
  exact Measurable.tsum (fun s=>measurable_const.mul (measurable_cellMass s))

lemma actual_branch_weight (q:ℝ≥0∞) (θ:ℝ) (hθ:0≤θ ∧ θ<Real.pi)
    (l r:WP.V5.BC.Shape) :
    q^(BinaryTree.node () l r).numLeaves*WP.V5.BC.cellMeasure θ (.node () l r) univ =
      ∫⁻ p:Angle, if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
        (q^l.numLeaves*WP.V5.BC.cellMeasure p.1 l univ)*
          (q^r.numLeaves*WP.V5.BC.cellMeasure p.2 r univ) else 0 := by
  classical
  rw [actual_branch_cell_mass θ hθ]
  have hm : Measurable (fun p:Angle=>if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
      WP.V5.BC.cellMeasure p.1 l univ*WP.V5.BC.cellMeasure p.2 r univ else 0) := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
    · exact ((measurable_cellMass l).comp measurable_fst).mul
        ((measurable_cellMass r).comp measurable_snd)
    · exact measurable_const
  rw [←lintegral_const_mul _ hm]
  apply lintegral_congr
  intro p
  split_ifs
  · simp only [BinaryTree.numLeaves,pow_add]
    ring
  · simp only [mul_zero]

lemma weightedActualCells_equation (q:ℝ≥0∞) (θ:ℝ) (hθ:0≤θ ∧ θ<Real.pi) :
    weightedActualCells q θ=q+
      ∫⁻ p:Angle, if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
        weightedActualCells q p.1*weightedActualCells q p.2 else 0 := by
  classical
  rw [weightedActualCells,actual_shape_tsum_split]
  simp only [show (.nil:WP.V5.BC.Shape).numLeaves=1 by rfl,actual_nil_cell_mass θ hθ,pow_one,mul_one]
  congr 1
  simp_rw [actual_branch_weight q θ hθ]
  have hm (l r:WP.V5.BC.Shape) : Measurable (fun p:Angle=>
      if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
        (q^l.numLeaves*WP.V5.BC.cellMeasure p.1 l univ)*
          (q^r.numLeaves*WP.V5.BC.cellMeasure p.2 r univ) else 0) := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
    · exact (measurable_const.mul ((measurable_cellMass l).comp measurable_fst)).mul
        (measurable_const.mul ((measurable_cellMass r).comp measurable_snd))
    · exact measurable_const
  rw [←ENNReal.tsum_prod,←lintegral_tsum (fun i:WP.V5.BC.Shape×WP.V5.BC.Shape=>
    (hm i.1 i.2).aemeasurable)]
  apply lintegral_congr
  intro p
  split_ifs with hp
  · simp only [weightedActualCells]
    rw [ENNReal.tsum_prod']
    dsimp only
    rw [←ENNReal.tsum_mul_right]
    apply tsum_congr
    intro l
    exact ENNReal.tsum_mul_left (a:=q^l.numLeaves*WP.V5.BC.cellMeasure p.1 l univ)
      (f:=fun b:WP.V5.BC.Shape=>q^b.numLeaves*WP.V5.BC.cellMeasure p.2 b univ)
  · simp only [tsum_zero]

end WP.V5.Brownian.BC.CoefficientRoot
