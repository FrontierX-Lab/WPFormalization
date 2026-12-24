import Papers.WP.Proof.Local.FixedTuple.Definitions

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

lemma continuous_readTuple (Gamma : SurfaceGroup) (j : ℕ) (a : PrimitiveDeckTuple Gamma j) :
    Continuous (fun h : PSL2 => readTuple Gamma j h a) := by
  exact continuous_pi fun _i => (continuous_inv.mul continuous_const).mul continuous_id

lemma measurableSet_windowFrames (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (a : PrimitiveDeckTuple Gamma j) : MeasurableSet (windowFrames Gamma R j a) := by
  exact (measurableSet_tupleWindow R j).preimage (continuous_readTuple Gamma j a).measurable

/-- ANY fixed intrinsic tuple subset gives a Borel raw-frame observable,
because its index set consists of countably many ACTUAL deck tuples. This
is a theorem, not a tuple-law measurability field. -/
theorem measurable_tupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) : Measurable (tupleSum Gamma R j S f) := by
  apply Measurable.tsum
  intro a
  by_cases ha : a ∈ S
  · simp only [ha,ite_true]
    exact (hf.comp (continuous_readTuple Gamma j a).measurable).indicator
      (measurableSet_windowFrames Gamma R j a)
  · simp only [ha,ite_false]
    exact measurable_const

end WP.V5.Local.FixedTuple
