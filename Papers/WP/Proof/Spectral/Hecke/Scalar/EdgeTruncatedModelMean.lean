import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeCutoffIntegralSandwich
/-! Complete K.26 for every original smooth cutoff, proved for the same
actual Hecke profile and literal unbounded-domain Lebesgue integral. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

theorem edge_truncated_model_mean_proved (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) :
    ∃ C b₀ : ℝ, 0 < C ∧ 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      |(∫ y in Ici (0 : ℝ), edgeProfile y * χ (edgeProfile y / b)) - log (1 / b)| ≤ C := by
  obtain ⟨c,U,hc,hU,hComparison⟩ := actual_edge_profile_comparability
  obtain ⟨E,hE,hInitial⟩ := actual_edge_initial_integral_bound
  let C := E+|log c|+|log (2*U)|+1
  let b₀ := min c U
  refine ⟨C,b₀,by dsimp [C];positivity,lt_min hc hU,?_⟩
  intro b hb hb₀
  have hbc : b ≤ c := hb₀.trans (min_le_left _ _)
  have hbU : b ≤ U := hb₀.trans (min_le_right _ _)
  have hL : 0 ≤ c/b-1 := by have he : (1:ℝ) ≤ c/b := (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hbc);linarith
  have hR : 0 ≤ 2*U/b-1 := by have he := (le_div_iff₀ hb).mpr (show (1:ℝ)*b ≤ 2*U by linarith);linarith
  have hSandwich := actual_cutoff_integral_sandwich χ hχ b c U hb
    (fun y hy => (hComparison y hy).1) (fun y hy => (hComparison y hy).2)
  have hLower := hInitial (c/b-1) hL
  have hUpper := hInitial (2*U/b-1) hR
  have hLogL : log (1+(c/b-1))=log (1/b)+log c := by
    rw [show 1+(c/b-1)=c/b by ring,log_div hc.ne' hb.ne',log_div one_ne_zero hb.ne',log_one]
    ring
  have hLogR : log (1+(2*U/b-1))=log (1/b)+log (2*U) := by
    rw [show 1+(2*U/b-1)=2*U/b by ring,log_div (by positivity : 2*U≠0) hb.ne',log_div one_ne_zero hb.ne',log_one]
    ring
  rw [hLogL] at hLower
  rw [hLogR] at hUpper
  change |(∫y:ℝ in Ici 0,modelMeanIntegrand χ b y)-log (1/b)| ≤ C
  rw [abs_le]
  dsimp only [C]
  constructor
  · have hl := (abs_le.mp hLower).1
    linarith [hSandwich.1,neg_abs_le (log c),abs_nonneg (log (2*U))]
  · have hu := (abs_le.mp hUpper).2
    linarith [hSandwich.2,le_abs_self (log (2*U)),abs_nonneg (log c)]

end WP.V5.Spectral.HeckeScalarProof
