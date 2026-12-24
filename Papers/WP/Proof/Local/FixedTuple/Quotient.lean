import Papers.WP.Proof.Local.FixedTuple.Conjugation
import Mathlib.Topology.Algebra.ProperAction.Basic

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Function Topology
open scoped ENNReal
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

lemma frameBundle_t2 (Gamma : SurfaceGroup) : T2Space (FrameBundle Gamma) := by
  let : IsClosed (Gamma.val.group : Set PSL2) := Gamma.val.closedGroup.isClosed'
  exact inferInstanceAs (T2Space (Quotient (MulAction.orbitRel (Deck Gamma) PSL2)))

lemma frameBundle_secondCountable (Gamma : SurfaceGroup) :
    SecondCountableTopology (FrameBundle Gamma) :=
  (MulAction.isOpenQuotientMap_quotientMk (Γ := Deck Gamma) (T := PSL2)).secondCountableTopology

/-- A literal observable on the ACTUAL oriented frame quotient, descended
from the proved representative invariance. No forgetful GHP dictionary is
used and no law/limit is a field. -/
def quotientTupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ≥0∞) : FrameBundle Gamma → ℝ≥0∞ :=
  Quotient.lift (tupleSum Gamma R j S f) (by
    intro h k hhk
    obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hhk
    exact tupleSum_deck_mul Gamma R j S hS f a k)

@[simp] lemma quotientTupleSum_projection (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ≥0∞) (h : PSL2) :
    quotientTupleSum Gamma R j S hS f (frameProjection Gamma h)=tupleSum Gamma R j S f h := rfl

/-- Borel measurability on the ACTUAL quotient, proved via the continuous
surjective quotient map from the actual Polish PSL group. -/
theorem measurable_quotientTupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (quotientTupleSum Gamma R j S hS f) := by
  let := frameBundle_t2 Gamma
  let := frameBundle_secondCountable Gamma
  apply (Measurable.measurable_comp_iff_of_surjective
    (continuous_frameProjection Gamma).measurable
    (show Surjective (frameProjection Gamma) from Quotient.mk_surjective)).mp
  exact measurable_tupleSum Gamma R j S f hf

end WP.V5.Local.FixedTuple
