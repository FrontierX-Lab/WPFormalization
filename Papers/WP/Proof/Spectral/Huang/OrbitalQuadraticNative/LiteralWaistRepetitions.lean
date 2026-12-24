import Papers.WP.Proof.Spectral.Huang.OrbitalQuadraticNative.RepetitionSecondDifference
import Papers.WP.Proof.Analysis.BoundaryFactorBasic

noncomputable section
namespace WP.V5.Spectral.OrbitalQuadraticNativeProof
open WP WP.V5.Spectral.RetainedProof MeasureTheory Set Real

/-- Literal weight of the two oriented primitive waists and all repetitions.
No identification with an arbitrary native or F_s geometric model is assumed. -/
def literalWaistRepetitions (f:ℝ→ℝ)(s:ℝ) : ℝ :=
  ∑'j:ℕ,s*f (((j+1:ℕ):ℝ)*s)/sinh (((j+1:ℕ):ℝ)*s/2)

lemma simple_quadratic_series_waist (f:ℝ→ℝ)(s:ℝ)(hs:0<s) :
    repetitionSeries f (fun x=>boundaryFactor 0 x/(4*Real.pi^2)) s=
      (sinh (s/2)/(4*Real.pi^2))*literalWaistRepetitions f s := by
  unfold repetitionSeries literalWaistRepetitions
  rw [←tsum_mul_left]
  apply tsum_congr
  intro j
  have ha:0<((j+1:ℕ):ℝ)*s/2 := by positivity
  have hn:sinh (((j+1:ℕ):ℝ)*s/2)≠0 := (sinh_pos_iff.mpr ha).ne'
  unfold repetitionTerm
  dsimp only
  rw [(boundary_factor_endpoints s).1,ite_eq_right hs.ne']
  field_simp [hs.ne',hn,Real.pi_ne_zero]

/-- Exact physical waist integral, preserving both oriented primitive weights,
all repetitions, the original positive length domain and4pi^2. -/
lemma simple_quadratic_integral_waist (f:ℝ→ℝ) :
    repetitionIntegral f (fun x=>boundaryFactor 0 x/(4*Real.pi^2))=
      ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*literalWaistRepetitions f s := by
  exact setIntegral_congr_fun measurableSet_Ioi (fun s hs=>simple_quadratic_series_waist f s hs)

end WP.V5.Spectral.OrbitalQuadraticNativeProof
