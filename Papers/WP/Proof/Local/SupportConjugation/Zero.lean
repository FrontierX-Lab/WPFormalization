import Papers.WP.Proof.Local.SupportConjugation.FullSupport

noncomputable section
set_option autoImplicit false
universe u
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple
open WP.External.HyperbolicPacking

lemma graphHullFillsDomain_empty (S : QuotientSurface.{u}) : ¬graphHullFillsDomain S ∅ := by
  rintro ⟨c,_hc⟩
  have he : upstairsGraph S ∅=∅ := by simp only [upstairsGraph,preimage_empty,inter_empty]
  have hEmpty : IsEmpty (ConnectedComponents (upstairsGraph S ∅)) := by
    rw [he]
    exact ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  let := hEmpty
  exact isEmptyElim c

lemma wordGraph_order_zero (S : QuotientSurface.{u}) (a : Fin 0 → PSL2) : wordGraph S a=∅ := by
  simp [wordGraph,axialWords,shortBasedWords,basedLetters]

/-- Empty tuples have NO nonannular graph support. This does not alter their
separate original factorial0/prelimit mass, which remains exactly one. -/
lemma wordHullFillsDomain_order_zero (S : QuotientSurface.{u}) (a : Fin 0 → PSL2) :
    ¬wordHullFillsDomain S a := by
  unfold wordHullFillsDomain
  rw [wordGraph_order_zero]
  exact graphHullFillsDomain_empty S

lemma coreFullSupportSubset_order_zero (S : QuotientSurface.{u}) (h : DeckRegularity S) :
    coreFullSupportSubset S h 0=∅ := by
  ext a
  simp only [coreFullSupportSubset,mem_ofPred_eq,mem_empty_iff_false,iff_false]
  exact wordHullFillsDomain_order_zero S _

lemma nonannular_order_zero_sum (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (R : ℝ) (f : (Fin 0 → PSL2) → ℝ≥0∞) (g : PSL2) :
    tupleSum (sourceGroup S h) R 0 (coreFullSupportSubset S h 0) f g=0 := by
  rw [coreFullSupportSubset_order_zero]
  simp only [tupleSum,mem_empty_iff_false,ite_false,tsum_zero]

end WP.V5.Local.SupportConjugation
