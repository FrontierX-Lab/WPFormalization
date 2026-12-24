import Papers.WP.Proof.Critical.CutCuspLabels

noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.FullJointMatching
open WP.Critical Finset

/-- Exact labelled-cusp multiplicity, including empty fibres and the
zero-exterior two-root branch. No cusp assignment is quotiented away. -/
theorem complete_cusp_histogram_NN (n Q:ℕ)(w:(Fin Q→₀ℕ)→ℝ≥0∞):
    (∑cs:Fin n→Fin Q,w (cutCuspHistogram cs))=
      ∑a∈finsuppAntidiag (Finset.univ:Finset (Fin Q)) n,
        ((n.factorial:ℝ≥0∞)/(∏v:Fin Q,((a v).factorial:ℝ≥0∞)))*w a := by
  have hmaps:∀cs∈(univ:Finset (Fin n→Fin Q)),cutCuspHistogram cs∈finsuppAntidiag univ n:=
    fun cs _=>cutCuspHistogram_mem cs
  have he:=sum_fiberwise_of_maps_to' hmaps w
  rw [←he]
  apply sum_congr rfl
  intro a ha
  have hsum: a.sum (fun _ m=>m)=n:=(mem_finsuppAntidiag'.mp ha).1
  have hr:=cutCuspLabels_card_real n Q a hsum
  have hd:0<(∏v:Fin Q,((a v).factorial:ℝ)):=by positivity
  have hn:=congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_prod_of_nonneg (fun _ _=>Nat.cast_nonneg _)] at hn
  simp only [ENNReal.ofReal_natCast] at hn
  simpa only [sum_const,nsmul_eq_mul] using congrArg (fun z:ℝ≥0∞=>z*w a) hn

/-- The signed version retains the identical literal n!/prod a! factor. -/
theorem complete_cusp_histogram_real (n Q:ℕ)(w:(Fin Q→₀ℕ)→ℝ):
    (∑cs:Fin n→Fin Q,w (cutCuspHistogram cs))=
      ∑a∈finsuppAntidiag (Finset.univ:Finset (Fin Q)) n,
        ((n.factorial:ℝ)/(∏v:Fin Q,((a v).factorial:ℝ)))*w a := by
  have hmaps:∀cs∈(univ:Finset (Fin n→Fin Q)),cutCuspHistogram cs∈finsuppAntidiag univ n:=
    fun cs _=>cutCuspHistogram_mem cs
  have he:=sum_fiberwise_of_maps_to' hmaps w
  rw [←he]
  apply sum_congr rfl
  intro a ha
  have hsum: a.sum (fun _ m=>m)=n:=(mem_finsuppAntidiag'.mp ha).1
  simpa only [sum_const,nsmul_eq_mul] using
    congrArg (fun z:ℝ=>z*w a) (cutCuspLabels_card_real n Q a hsum)

end WP.V5.Stage1.FullJointMatching
