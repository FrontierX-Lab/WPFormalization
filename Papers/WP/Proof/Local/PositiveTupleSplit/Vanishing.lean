import Papers.WP.Proof.Local.PositiveTupleSplit.Partition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleAnnular
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)

lemma cyclic_actual_tuple_order_le_two {j : ℕ} (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (he : ∃ c : PSL2, tupleGeneratedGroup (fun i => (a.val i : PSL2))=Subgroup.zpowers c) : j≤2 :=
  cyclic_generated_tuple_order_le_two _ (fun i => (a.val i : PSL2)) a.property.2
    (fun _i _k hik => a.property.1 (Subtype.ext hik)) he

lemma parabolicTuple_order_le_two {j : ℕ} (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (ha : a∈parabolicTupleSubset B h j) : j≤2 := by
  obtain ⟨p,_hp,hH,_⟩ := ha
  exact cyclic_actual_tuple_order_le_two B h a ⟨p,hH⟩

lemma simpleCyclicTuple_order_le_two {j : ℕ} (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (ha : a∈simpleCyclicTupleSubset B hc h j) : j≤2 := by
  obtain ⟨r,hH,_⟩ := ha
  exact cyclic_actual_tuple_order_le_two B h a ⟨(r.deck : PSL2),hH⟩

lemma parabolicTupleSubset_eq_empty (j : ℕ) (hj : 2<j) : parabolicTupleSubset B h j=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact (not_le_of_gt hj) (parabolicTuple_order_le_two B h a ha)

lemma simpleCyclicTupleSubset_eq_empty (j : ℕ) (hj : 2<j) : simpleCyclicTupleSubset B hc h j=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact (not_le_of_gt hj) (simpleCyclicTuple_order_le_two B hc h a ha)

/-- All elementary contributions vanish above order two, for arbitrary
radii and arbitrary full-frame tests. Both signs are already in the actual
primitive catalogue, and no extra factor two occurs. -/
theorem elementary_quotientTupleSums_eq_zero (R : ℝ) (j : ℕ) (hj : 2<j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle (sourceGroup B.surface h)) :
    quotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) f fr=0 ∧
    quotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr=0 := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change tupleSum _ R j _ f x=0 ∧ tupleSum _ R j _ f x=0
    simp only [parabolicTupleSubset_eq_empty B h j hj,simpleCyclicTupleSubset_eq_empty B hc h j hj]
    simp [tupleSum]

end WP.V5.Stage1.PositiveTupleSplit
