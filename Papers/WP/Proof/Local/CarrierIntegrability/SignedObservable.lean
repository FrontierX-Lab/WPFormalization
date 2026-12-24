import Papers.WP.Proof.Local.CarrierIntegrability.Absolute

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.CarrierIntegrability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof

/-- The actual signed tuple observable on the SAME frame quotient. Positive
and negative parts use the already proved literal finite primitive-window
sum; the theorem below identifies this definition with that original sum. -/
def signedQuotientTupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle Gamma) : ℝ :=
  (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (f a)) fr).toReal-
    (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (-f a)) fr).toReal

theorem signedQuotientTupleSum_projection (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ) (x : PSL2) :
    signedQuotientTupleSum Gamma R j S hS f (frameProjection Gamma x)=
      ∑ t : OrderedTuple (framedConfiguration Gamma R x).atoms j,
        if unreadTuple Gamma R j x t ∈ S then f (fun i => (t.val i).val) else 0 := by
  unfold signedQuotientTupleSum
  rw [quotientTupleSum_projection,quotientTupleSum_projection,tupleSum_eq_finite,tupleSum_eq_finite]
  rw [ENNReal.toReal_sum (by intro t _; split_ifs <;> simp),
    ENNReal.toReal_sum (by intro t _; split_ifs <;> simp),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _ht
  split_ifs with hs
  · by_cases hf : 0≤f (fun i => (t.val i).val)
    · simp [ENNReal.toReal_ofReal',max_eq_left hf,max_eq_right (neg_nonpos.mpr hf)]
    · have hn : f (fun i => (t.val i).val)≤0 := le_of_not_ge hf
      simp [ENNReal.toReal_ofReal',max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
  · simp

end WP.V5.Local.CarrierIntegrability
