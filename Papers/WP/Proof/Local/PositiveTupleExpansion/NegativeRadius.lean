import Papers.WP.Proof.Local.PositiveTupleExpansion.CarrierIF

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Local.CarrierIntegrability WP.V5.Stage1.CyclicUnfold

/-- Positive-order observables in a negative displacement window are zero
on every actual group, without any coarea, test or support restriction. -/
theorem negative_window_quotient_sum (Gamma : SurfaceGroup) (R : ℝ) (hR : R<0)
    (j : ℕ) (hj : 0<j) (S : Set (PrimitiveDeckTuple Gamma j))
    (hS : ConjugationInvariant Gamma j S) (f : (Fin j→PSL2)→ℝ≥0∞) (fr : FrameBundle Gamma) :
    quotientTupleSum Gamma R j S hS f fr=0 := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change tupleSum Gamma R j S f x=0
    have hw : ∀ a : PrimitiveDeckTuple Gamma j,x∉windowFrames Gamma R j a := by
      intro a ha
      have hh:=ha ⟨0,hj⟩
      exact (not_le_of_gt hR) ((dist_nonneg : 0≤displacement (readTuple Gamma j x a ⟨0,hj⟩)).trans hh)
    unfold tupleSum
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    split_ifs
    · exact Set.indicator_of_notMem (hw a) _
    · rfl

theorem negative_window_signed_sum (Gamma : SurfaceGroup) (R : ℝ) (hR : R<0)
    (j : ℕ) (hj : 0<j) (S : Set (PrimitiveDeckTuple Gamma j))
    (hS : ConjugationInvariant Gamma j S) (f : (Fin j→PSL2)→ℝ) (fr : FrameBundle Gamma) :
    signedQuotientTupleSum Gamma R j S hS f fr=0 := by
  unfold signedQuotientTupleSum
  rw [negative_window_quotient_sum Gamma R hR j hj,negative_window_quotient_sum Gamma R hR j hj]
  simp

end WP.V5.Stage1.CyclicModels
