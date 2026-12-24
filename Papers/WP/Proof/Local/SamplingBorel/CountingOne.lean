import Papers.WP.Proof.Local.FixedTuple.Quotient
import Papers.WP.Proof.Local.FixedTuple.FiniteSum
import Papers.WP.Proof.Local.FiniteFactorial.CountingPower

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Local.SamplingBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof WP.V5.Local.Factorial.ExpectedProof

/-- Literal ordered one-tuples of a finite configuration are its atoms.
No extra injectivity hypothesis on arbitrary test input is introduced. -/
def orderedOneEquiv {α : Type u} (q : Configuration α) : OrderedTuple q.atoms 1 ≃ q.atoms where
  toFun t := t.val 0
  invFun x := ⟨fun _=>x,fun _ _ _=>Subsingleton.elim _ _⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    exact congrArg t.val (Subsingleton.elim 0 i)
  right_inv _ := rfl

theorem allTupleSubset_invariant (Gamma : SurfaceGroup) (j : ℕ) :
    ConjugationInvariant Gamma j univ := by
  intro g a
  simp

/-- Each counting-measure evaluation of the actual frame configuration is
the already proved actual ordered-one-tuple observable. This preserves the
canonical evaluation sigma algebra, rather than Finset-membership sigma. -/
theorem counting_frame_eval_eq_tupleOne (Gamma : SurfaceGroup) (R : ℝ)
    (s : Set PSL2) (hs : MeasurableSet s) (fr : FrameBundle Gamma) :
    (frameConfiguration Gamma R fr).countingMeasure s=
      quotientTupleSum Gamma R 1 univ (allTupleSubset_invariant Gamma 1)
        (fun a=>if a 0∈s then 1 else 0) fr := by
  induction fr using Quotient.inductionOn with
  | h h =>
    change (framedConfiguration Gamma R h).countingMeasure s=
      quotientTupleSum Gamma R 1 univ _ _ (frameProjection Gamma h)
    rw [countingMeasure_apply _ s hs,quotientTupleSum_projection,tupleSum_eq_finite]
    simp only [Set.mem_univ,ite_true]
    exact ((orderedOneEquiv (framedConfiguration Gamma R h)).sum_comp
      (fun x=>if x.val∈s then (1:ℝ≥0∞) else 0)).symm

end WP.V5.Local.SamplingBorel
