import Papers.WP.Proof.Spectral.Huang.Simple.RepetitionAlgebra

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open MeasureTheory Set Finset Real

lemma repetition_series_sub (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| → f x=0)
    (U V:ℝ→ℝ)(ℓ:ℝ)(hℓ:0<ℓ) :
    repetitionSeries f (fun x=>U x-V x) ℓ=repetitionSeries f U ℓ-repetitionSeries f V ℓ := by
  unfold repetitionSeries
  calc
    _ = ∑'j:ℕ,(repetitionTerm f U j ℓ-repetitionTerm f V j ℓ):=by
      apply tsum_congr
      intro j
      unfold repetitionTerm
      ring
    _ = _ := (repetition_summable f T hcut U ℓ hℓ).tsum_sub (repetition_summable f T hcut V ℓ hℓ)

lemma repetition_series_div_const (f W:ℝ→ℝ)(c ℓ:ℝ) :
    repetitionSeries f (fun x=>W x/c) ℓ=repetitionSeries f W ℓ/c := by
  have he:(fun x=>W x/c)=(fun x=>c⁻¹*W x):=by funext x;ring
  rw [he,repetition_series_const_mul]
  ring

lemma repetition_series_finsetSum (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| → f x=0)
    (J:Finset ℕ)(a:ℕ→ℝ→ℝ)(ℓ:ℝ)(hℓ:0<ℓ) :
    repetitionSeries f (fun x=>∑j∈J,a j x) ℓ=∑j∈J,repetitionSeries f (a j) ℓ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [sum_empty,repetitionSeries,repetitionTerm,mul_zero,tsum_zero]
  | @insert j J hj ih =>
    simp only [sum_insert hj]
    rw [repetition_series_add f T hcut (a j) (fun x=>∑j∈J,a j x) ℓ hℓ,ih]

/-- Exact signed repetition-integral algebra, with every coefficient integral
proved integrable before finite sum/scalar interchange. -/
theorem repetition_prefix_integral_identity (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| → f x=0)
    (W U:ℝ→ℝ)(a:ℕ→ℝ→ℝ)(J:Finset ℕ)(g:ℝ)
    (hU:IntegrableOn (repetitionSeries f U) (Ioi 0) volume)
    (ha:∀j∈J,IntegrableOn (repetitionSeries f (a j)) (Ioi 0) volume)
    (herr:IntegrableOn (repetitionSeries f (fun x=>W x-U x-∑j∈J,a j x/g^j)) (Ioi 0) volume) :
    IntegrableOn (repetitionSeries f W) (Ioi 0) volume ∧
      repetitionIntegral f (fun x=>W x-U x-∑j∈J,a j x/g^j)=
        repetitionIntegral f W-repetitionIntegral f U-∑j∈J,repetitionIntegral f (a j)/g^j := by
  have hprefix:IntegrableOn (fun x=>∑j∈J,repetitionSeries f (a j) x/g^j) (Ioi 0) volume :=
    integrable_finsetSum _ (fun j hj=>(ha j hj).div_const _)
  have hpoint (x:ℝ)(hx:0<x) : repetitionSeries f (fun x=>W x-U x-∑j∈J,a j x/g^j) x=
      repetitionSeries f W x-repetitionSeries f U x-∑j∈J,repetitionSeries f (a j) x/g^j := by
    rw [repetition_series_sub f T hcut (fun x=>W x-U x) (fun x=>∑j∈J,a j x/g^j) x hx,
      repetition_series_sub f T hcut W U x hx,repetition_series_finsetSum f T hcut J (fun j x=>a j x/g^j) x hx]
    simp_rw [repetition_series_div_const]
  have hactual:IntegrableOn (repetitionSeries f W) (Ioi 0) volume := by
    apply ((herr.add hU).add hprefix).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.add_apply]
    rw [hpoint x hx]
    ring
  refine ⟨hactual,?_⟩
  have hi:repetitionIntegral f (fun x=>W x-U x-∑j∈J,a j x/g^j)=
      ∫x in Ioi 0,(repetitionSeries f W x-repetitionSeries f U x-∑j∈J,repetitionSeries f (a j) x/g^j):=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx=>hpoint x hx)
  have hdiff:IntegrableOn (fun x=>repetitionSeries f W x-repetitionSeries f U x) (Ioi 0) volume:=hactual.sub hU
  rw [hi,integral_sub hdiff hprefix,integral_sub hactual hU,
    integral_finsetSum _ (fun j hj=>(ha j hj).div_const _)]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact integral_div _ _

end WP.V5.Spectral.RetainedProof
