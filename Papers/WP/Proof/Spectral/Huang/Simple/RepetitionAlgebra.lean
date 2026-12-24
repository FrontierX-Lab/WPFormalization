import Papers.WP.Proof.Spectral.Huang.Simple.RepetitionObjects
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open MeasureTheory Set Finset Real

/-- Every literal positive-length repetition series is actually finitely
supported in its repetition index; no summability field is introduced. -/
lemma repetition_summable (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| → f x=0)
    (W:ℝ→ℝ)(ℓ:ℝ)(hℓ:0<ℓ) : Summable (fun j:ℕ=>repetitionTerm f W j ℓ) := by
  apply summable_of_hasFiniteSupport
  apply (Finset.finite_toSet (range (⌊T/ℓ⌋₊+1))).subset
  intro j hj
  by_contra hnot
  have hlarge:⌊T/ℓ⌋₊<j+1:=by simp only [Finset.mem_coe,Finset.mem_range] at hnot;omega
  have hz:=huang_repetition_vanish f T hcut hℓ hlarge
  exact hj (by simp only [repetitionTerm,hz,mul_zero,zero_div,zero_mul])

lemma repetition_series_add (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| → f x=0)
    (U V:ℝ→ℝ)(ℓ:ℝ)(hℓ:0<ℓ) :
    repetitionSeries f (fun x=>U x+V x) ℓ=repetitionSeries f U ℓ+repetitionSeries f V ℓ := by
  unfold repetitionSeries
  calc
    _ = ∑'j:ℕ,(repetitionTerm f U j ℓ+repetitionTerm f V j ℓ):=by
      apply tsum_congr
      intro j
      unfold repetitionTerm
      ring
    _ = _ := (repetition_summable f T hcut U ℓ hℓ).tsum_add (repetition_summable f T hcut V ℓ hℓ)

lemma repetition_series_const_mul (f W:ℝ→ℝ)(c ℓ:ℝ) :
    repetitionSeries f (fun x=>c*W x) ℓ=c*repetitionSeries f W ℓ := by
  unfold repetitionSeries
  calc
    _ = ∑'j:ℕ,c*repetitionTerm f W j ℓ:=by apply tsum_congr;intro j;unfold repetitionTerm;ring
    _ = _:=tsum_mul_left

lemma repetition_integral_congr (f U V:ℝ→ℝ)(hUV:∀x:ℝ,0<x → U x=V x) :
    repetitionIntegral f U=repetitionIntegral f V := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ℓ hℓ
  unfold repetitionSeries
  apply tsum_congr
  intro j
  unfold repetitionTerm
  rw [hUV ℓ hℓ]

lemma repetition_integral_add (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| → f x=0)(U V:ℝ→ℝ)
    (hU:IntegrableOn (repetitionSeries f U) (Ioi 0) volume)
    (hV:IntegrableOn (repetitionSeries f V) (Ioi 0) volume) :
    repetitionIntegral f (fun x=>U x+V x)=repetitionIntegral f U+repetitionIntegral f V := by
  calc
    _ = ∫ℓ in Ioi 0,(repetitionSeries f U ℓ+repetitionSeries f V ℓ):=
      setIntegral_congr_fun measurableSet_Ioi (fun ℓ hℓ=>repetition_series_add f T hcut U V ℓ hℓ)
    _ = _:=integral_add hU hV

lemma repetition_integral_const_mul (f W:ℝ→ℝ)(c:ℝ) :
    repetitionIntegral f (fun x=>c*W x)=c*repetitionIntegral f W := by
  unfold repetitionIntegral
  simp_rw [repetition_series_const_mul]
  exact integral_const_mul _ _

end WP.V5.Spectral.RetainedProof
