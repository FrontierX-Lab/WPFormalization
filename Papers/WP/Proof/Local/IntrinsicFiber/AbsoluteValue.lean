import Papers.WP.Proof.Local.IntrinsicFiber.Nonnegative
import Papers.WP.Proof.Local.CarrierIntegrability.Parts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Local.IntrinsicFiber
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof WP.V5.Local.CarrierIntegrability

/-- Actual signed tuple triangle inequality, proved on the literal finite
ordered primitive-window sum, with no integrability/statistical premise. -/
theorem abs_signed_tuple_le_absolute (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle Gamma) :
    |signedQuotientTupleSum Gamma R j S hS f fr|≤
      (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) fr).toReal := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change |signedQuotientTupleSum Gamma R j S hS f (frameProjection Gamma x)|≤
      (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) (frameProjection Gamma x)).toReal
    rw [signedQuotientTupleSum_projection,quotientTupleSum_projection,tupleSum_eq_finite]
    rw [ENNReal.toReal_sum (by intro t _; split_ifs <;> simp)]
    calc
      _ ≤ ∑ t : OrderedTuple (framedConfiguration Gamma R x).atoms j,
          |if unreadTuple Gamma R j x t ∈ S then f (fun i => (t.val i).val) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _ht
        split_ifs <;> simp only [ENNReal.toReal_ofReal (abs_nonneg _),abs_zero,ENNReal.toReal_zero]

/-- Generic analytic bridge on the actual tuple observable. Its finite
absolute-integral bound is derived internally in the final native theorem,
never an extra paper-bound/interface premise there. -/
theorem signed_tuple_integral_le_of_absolute_bound (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (mu : Measure (FrameBundle Gamma))
    (K : ℝ≥0∞) (hK : K≠⊤)
    (hBound : (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) fr ∂mu)≤K) :
    |∫ fr, signedQuotientTupleSum Gamma R j S hS f fr ∂mu|≤K.toReal := by
  have hAbs := ne_top_of_le_ne_top hK hBound
  have hMeas := measurable_quotientTupleSum Gamma R j S hS _ hf.abs.ennreal_ofReal
  have hIntAbs := integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable hAbs
  have hInt := (signed_integral_parts Gamma R j S hS f hf mu hAbs).1
  calc
    _ ≤ ∫ fr, |signedQuotientTupleSum Gamma R j S hS f fr| ∂mu := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (signedQuotientTupleSum Gamma R j S hS f)
    _ ≤ ∫ fr, (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) fr).toReal ∂mu :=
      integral_mono hInt.abs hIntAbs (abs_signed_tuple_le_absolute Gamma R j S hS f)
    _ = _ := integral_toReal hMeas.aemeasurable (ae_lt_top hMeas hAbs)
    _ ≤ _ := (ENNReal.toReal_le_toReal hAbs hK).mpr hBound

end WP.V5.Local.IntrinsicFiber
