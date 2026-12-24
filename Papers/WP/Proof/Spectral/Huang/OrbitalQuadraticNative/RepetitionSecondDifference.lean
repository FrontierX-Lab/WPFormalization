import Papers.WP.Proof.Spectral.Huang.Simple.RepetitionAlgebra

noncomputable section
namespace WP.V5.Spectral.OrbitalQuadraticNativeProof
open WP.V5.Spectral.RetainedProof MeasureTheory Set

/-- Genuine signed three-term linearity of the original repetition series;
compact support supplies its actual summability, not a field. -/
lemma repetition_series_linear_three (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| →f x=0)
    (U V W:ℝ→ℝ)(ell:ℝ)(hell:0<ell) :
    repetitionSeries f (fun x=>U x-2*V x+W x) ell=
      repetitionSeries f U ell-2*repetitionSeries f V ell+repetitionSeries f W ell := by
  have he:(fun x=>U x-2*V x+W x)=(fun x=>(U x+(-2)*V x)+W x) := by
    funext x
    ring
  rw [he,repetition_series_add f T hcut _ W ell hell,
    repetition_series_add f T hcut U _ ell hell,repetition_series_const_mul]
  ring

/-- Signed integral linearity with honest integrability hypotheses on the
SAME literal repeated functions, not on a desired coefficient conclusion. -/
lemma repetition_integral_linear_three (f:ℝ→ℝ)(T:ℝ)(hcut:∀x,T < |x| →f x=0)
    (U V W:ℝ→ℝ)
    (hU:IntegrableOn (repetitionSeries f U) (Ioi 0) volume)
    (hV:IntegrableOn (repetitionSeries f V) (Ioi 0) volume)
    (hW:IntegrableOn (repetitionSeries f W) (Ioi 0) volume) :
    repetitionIntegral f (fun x=>U x-2*V x+W x)=
      repetitionIntegral f U-2*repetitionIntegral f V+repetitionIntegral f W := by
  unfold repetitionIntegral
  calc
    _ = ∫ell in Ioi 0,repetitionSeries f U ell-2*repetitionSeries f V ell+
        repetitionSeries f W ell :=
      setIntegral_congr_fun measurableSet_Ioi (fun ell hell=>
        repetition_series_linear_three f T hcut U V W ell hell)
    _ = (∫ell in Ioi 0,repetitionSeries f U ell-2*repetitionSeries f V ell)+
        ∫ell in Ioi 0,repetitionSeries f W ell :=
      integral_add (hU.sub (hV.const_mul 2)) hW
    _ = _ := by
      have hi : (∫ell in Ioi 0,repetitionSeries f U ell-2*repetitionSeries f V ell)=
          (∫ell in Ioi 0,repetitionSeries f U ell)-(∫ell in Ioi 0,2*repetitionSeries f V ell) :=
        integral_sub hU (hV.const_mul 2)
      rw [hi,integral_const_mul]

end WP.V5.Spectral.OrbitalQuadraticNativeProof
