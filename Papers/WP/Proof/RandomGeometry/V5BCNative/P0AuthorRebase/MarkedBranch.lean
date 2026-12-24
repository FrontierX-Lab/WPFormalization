import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedOrder

/-! Separating the part of the product input used by each of the two branches. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

private theorem marked_cell_inputs (S : ClassicalSpineSource FixedCutProduct.halfType)
    (l r : Shape) (A : Trajectory → ℝ≥0∞) (hA : Measurable A)
    (i : LeafNodeIndex (.node () l r)) (p : Coordinates (.node () l r)) :
    markedCell S (.node () l r) A i p =
      ∫⁻ f, ∫⁻ g, ∫⁻ v, A (assemble (.node () l r) p i (Sum.elim f g) v.val)
        ∂S.probability ∂inputLaw r ∂inputLaw l := by
  apply inputLaw_split
  apply Measurable.lintegral_prod_right
  exact hA.comp ((measurable_assemble _ i).comp
    (measurable_const.prodMk (measurable_fst.prodMk
      (measurable_subtype_coe.comp measurable_snd))))

theorem marked_cell_left (S : ClassicalSpineSource FixedCutProduct.halfType)
    (l r : Shape) (A : Trajectory → ℝ≥0∞) (hA : Measurable A)
    (z : Angle) (i : LeafNodeIndex l) (x : Coordinates l) :
    (∫⁻ y, markedCell S (.node () l r) A (Sum.inl i)
      ((WP.V5.BC.splitBranch l r).symm (z,x,y)) ∂chamber true z.2 r) =
      ∫⁻ f, ∫⁻ v, ∫⁻ y, ∫⁻ g, A
        (consTrajectory (true,z.swap,graft r y g) (assemble l x i f v.val))
        ∂inputLaw r ∂chamber true z.2 r ∂S.probability ∂inputLaw l := by
  let P := fun (y : Coordinates r) (f : forestInput l) (g : forestInput r)
      (v : Spine FixedCutProduct.halfType.val) =>
    A (consTrajectory (true,z.swap,graft r y g) (assemble l x i f v.val))
  have hp : Measurable (fun p : Coordinates r × forestInput l × forestInput r ×
      Spine FixedCutProduct.halfType.val => P p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    exact hA.comp (measurable_consTrajectory.comp
      ((measurable_const.prodMk (measurable_const.prodMk ((measurable_graft r).comp
        (measurable_fst.prodMk measurable_snd.snd.fst)))).prodMk
          ((measurable_assemble l i).comp (measurable_const.prodMk
            (measurable_snd.fst.prodMk (measurable_subtype_coe.comp measurable_snd.snd.snd))))))
  refine Eq.trans ?_ (marked_order_left _ _ _ _ P hp)
  apply lintegral_congr
  intro y
  have he := split_join l r z x y
  simp only [Prod.mk.injEq] at he
  rw [marked_cell_inputs S l r A hA]
  simp only [assemble_left, he.1, he.2.1, he.2.2, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem marked_cell_right (S : ClassicalSpineSource FixedCutProduct.halfType)
    (l r : Shape) (A : Trajectory → ℝ≥0∞) (hA : Measurable A)
    (z : Angle) (j : LeafNodeIndex r) (x : Coordinates l) :
    (∫⁻ y, markedCell S (.node () l r) A (Sum.inr j)
      ((WP.V5.BC.splitBranch l r).symm (z,x,y)) ∂chamber true z.2 r) =
      ∫⁻ f, ∫⁻ y, markedCell S r
        (fun v => A (consTrajectory (false,z,graft l x f) v)) j y
        ∂chamber true z.2 r ∂inputLaw l := by
  let P := fun (y : Coordinates r) (f : forestInput l) (g : forestInput r)
      (v : Spine FixedCutProduct.halfType.val) =>
    A (consTrajectory (false,z,graft l x f) (assemble r y j g v.val))
  have hp : Measurable (fun p : Coordinates r × forestInput l × forestInput r ×
      Spine FixedCutProduct.halfType.val => P p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    exact hA.comp (measurable_consTrajectory.comp
      ((measurable_const.prodMk (measurable_const.prodMk ((measurable_graft l).comp
        (measurable_const.prodMk measurable_snd.fst)))).prodMk
          ((measurable_assemble r j).comp (measurable_fst.prodMk
            (measurable_snd.snd.fst.prodMk
              (measurable_subtype_coe.comp measurable_snd.snd.snd))))))
  refine Eq.trans ?_ (marked_order_right _ _ _ _ P hp)
  apply lintegral_congr
  intro y
  have he := split_join l r z x y
  simp only [Prod.mk.injEq] at he
  rw [marked_cell_inputs S l r A hA]
  simp only [assemble_right, he.1, he.2.1, he.2.2, Sum.elim_inl, Sum.elim_inr]
  rfl

end WP.V5.Brownian.BC.P0AuthorRebase
