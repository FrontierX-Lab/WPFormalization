import Papers.WP.Proof.Local.TupleAnnular.ShortWordBounds

/-! The two deductions applied to the SAME actual framed primitive atoms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical Pointwise
namespace WP.V5.Local.TupleAnnular
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial.InversionProof

theorem actual_tuple_cyclic_order_le_two (Gamma : SurfaceGroup) (R : ℝ)
    (fr : FrameBundle Gamma) (j : ℕ)
    (t : OrderedTuple (frameConfiguration Gamma R fr).atoms j)
    (hcyclic : ∃ c : PSL2,
      tupleGeneratedGroup (fun i => (t.val i).val) = Subgroup.zpowers c) : j ≤ 2 := by
  revert t
  refine Quotient.inductionOn fr ?_
  intro h t hc
  apply cyclic_generated_tuple_order_le_two (reframedSurface Gamma h).val.group
    (fun i => (t.val i).val) ?_ ?_ hc
  · intro i
    exact ((mem_primitiveConfigurationExact (reframedSurface Gamma h) R _).mp
      (t.val i).property).1
  · intro i k he
    exact t.property (Subtype.ext he)

theorem actual_tuple_shortWord_budget (Gamma : SurfaceGroup) (R : ℝ)
    (hR : 0 ≤ R) (fr : FrameBundle Gamma) (j : ℕ)
    (t : OrderedTuple (frameConfiguration Gamma R fr).atoms j) :
    (shortBasedWords (fun i => (t.val i).val)).card ≤ 2 * j + (2 * j) ^ 2 ∧
      (∑ b ∈ shortBasedWords (fun i => (t.val i).val), displacement b) ≤
        2 * R * (2 * (j : ℝ) + (2 * (j : ℝ)) ^ 2) := by
  refine ⟨shortBasedWords_card_le _, shortBasedWords_total_displacement_le _ R hR ?_⟩
  intro i
  exact mem_frameConfiguration_window Gamma R fr _ (t.val i).property

end WP.V5.Local.TupleAnnular
