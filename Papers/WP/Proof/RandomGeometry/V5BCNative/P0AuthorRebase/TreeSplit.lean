import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedSplit
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.FiniteLaw

/-! Splitting an ordinary red tree into its two independent child forests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

theorem treeTerm_nil {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (A : FiniteTree → ℝ≥0∞) (hA : Measurable A) :
    treeTerm θ .nil A = ∫⁻ v, A v ∂finiteLaw (Real.pi / 2) := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  have hd : domain true θ .nil = univ := by
    apply eq_univ_of_forall
    intro x
    exact show 0 ≤ 2 * θ ∧ 2 * θ < Real.pi from
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc : chamber true θ .nil univ = 1 := by
    rw [chamber, hd, Measure.restrict_univ]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ)))) univ = 1
    rw [Measure.pi_univ]
    simp
  have he : (∫⁻ f, A (f ()) ∂inputLaw .nil) =
      ∫⁻ v, A v ∂criticalTreeMeasure (Real.pi / 2) :=
    (measurePreserving_eval
      (fun _ : LeafNodeIndex .nil => criticalTreeMeasure (Real.pi / 2)) ()).lintegral_comp hA
  rw [treeTerm, finiteLaw, lintegral_smul_measure]
  simp only [graft_nil, lintegral_const, hc, mul_one, BinaryTree.numLeaves, pow_one]
  exact congrArg (fun z => ENNReal.ofReal ordinaryQ * z) he

private def treeCell (s : Shape) (A : FiniteTree → ℝ≥0∞) (x : Coordinates s) :=
  ∫⁻ f, A (graft s x f) ∂inputLaw s

private theorem measurable_treeCell (s : Shape) {A : FiniteTree → ℝ≥0∞}
    (hA : Measurable A) : Measurable (treeCell s A) := by
  unfold treeCell
  apply Measurable.lintegral_prod_right
  exact hA.comp (measurable_graft s)

private theorem treeCell_node (l r : Shape) {A : FiniteTree → ℝ≥0∞} (hA : Measurable A)
    (z : Angle) (x : Coordinates l) :
    (∫⁻ y, treeCell (.node () l r) A
      ((WP.V5.BC.splitBranch l r).symm (z,x,y)) ∂chamber true z.2 r) =
      ∫⁻ f, ∫⁻ y, ∫⁻ g, A (joinTrees z (graft l x f) (graft r y g))
        ∂inputLaw r ∂chamber true z.2 r ∂inputLaw l := by
  let P := fun (y : Coordinates r) (f : forestInput l) (g : forestInput r) =>
    A (joinTrees z (graft l x f) (graft r y g))
  have hp : Measurable (fun p : (Coordinates r × forestInput l) × forestInput r =>
      P p.1.1 p.1.2 p.2) :=
    hA.comp (measurable_joinTrees.comp (((measurable_graft l).comp
      (measurable_const.prodMk measurable_fst.snd)).prodMk
        (((measurable_graft r).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
          measurable_const)))
  refine Eq.trans ?_ (lintegral_lintegral_swap hp.lintegral_prod_right.aemeasurable)
  apply lintegral_congr
  intro y
  have he := split_join l r z x y
  simp only [Prod.mk.injEq] at he
  unfold treeCell
  rw [inputLaw_split l r (fun f => A (graft (.node () l r)
    ((WP.V5.BC.splitBranch l r).symm (z,x,y)) f))
    (hA.comp ((measurable_graft _).comp (measurable_const.prodMk measurable_id)))]
  simp only [graft_node, he.1, he.2.1, he.2.2, Sum.elim_inl, Sum.elim_inr]

theorem treeTerm_node {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (l r : Shape) (A : FiniteTree → ℝ≥0∞) (hA : Measurable A) :
    treeTerm θ (.node () l r) A =
      ∫⁻ z in sector θ (Real.pi / 2),
        treeTerm z.1 l (fun a => treeTerm z.2 r (fun b => A (joinTrees z a b))) := by
  have hq (n : ℕ) : ENNReal.ofReal ordinaryQ ^ n ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  change ENNReal.ofReal ordinaryQ ^ (BinaryTree.node () l r).numLeaves *
    (∫⁻ x, treeCell (.node () l r) A x ∂chamber true θ (.node () l r)) = _
  rw [split_integral (red := true) hθ l r (treeCell _ A)
    (measurable_treeCell _ hA), ← lintegral_const_mul' _ _ (hq _)]
  apply lintegral_congr
  intro z
  rw [BinaryTree.numLeaves, pow_add, mul_assoc, treeTerm,
    ← lintegral_const_mul' _ _ (hq _)]
  congr 1
  apply lintegral_congr
  intro x
  rw [treeCell_node l r hA, ← lintegral_const_mul' _ _ (hq _)]
  rfl

end WP.V5.Brownian.BC.P0AuthorRebase
