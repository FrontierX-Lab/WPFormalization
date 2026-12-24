import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.Moments
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes

/-! Integrability of the actual original count is obtained from the finite
nonnegative cut integrals, not postulated as a moment or count interface. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.V5.Task2.ShortCurves MeasureTheory
open scoped Classical ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (MI : MirzakhaniIntegration G H T) {g n r : ℕ}

include RG C MI in
theorem original_factorial_integrable (hr : 0 < r) (hn : 2*r+3 ≤ n)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      ((planarCuspCount T X 2 L).descFactorial r : ℝ)) (wpProbability G g n) := by
  have hm := original_factorial_measurable T RG C MI (g:=g) (n:=n) hr L hL
  have hv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n
    (by unfold Stable; omega) (by omega)
  have hmass : G.wpMeasure g n (fun _ => 0) Set.univ ≠ 0 := by
    intro hz
    simp [cuspVolume, wpVolume, hz] at hv
  have hbox := pantsBox_lintegral_eq P G g (n-r) r (show r ≤ n-r by omega)
    (by unfold Stable; omega) L
  change pantsOrthantCutIntegral P g n r (by omega) L = _ at hbox
  have hfin : (∫⁻ X : G.Moduli g n (fun _ => 0),
      ((planarCuspCount T X 2 L).descFactorial r : ℝ≥0∞) ∂wpProbability G g n) ≠ ⊤ := by
    rw [original_factorial_probability_lintegral T RG C MI hr hn L hL, hbox]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hmass)
      (by simp)) (by simp)
  simpa only [ENNReal.toReal_natCast] using
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin

include RG C MI in
theorem original_count_memLp_two (hn : 7 ≤ n)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    MemLp (fun X : G.Moduli g n (fun _ => 0) => (planarCuspCount T X 2 L : ℝ))
      2 (wpProbability G g n) := by
  have h1 := original_factorial_integrable T RG C MI (g:=g) (n:=n) (r:=1) (by decide) (by omega) L hL
  have h2 := original_factorial_integrable T RG C MI (g:=g) (n:=n) (r:=2) (by decide) (by omega) L hL
  simp only [Nat.descFactorial_one] at h1
  simp only [cast_descFactorial_two] at h2
  apply (memLp_two_iff_integrable_sq
    (original_count_real_measurable T RG C MI L hL).aestronglyMeasurable).mpr
  convert h2.add h1 using 1
  ext X
  simp only [Pi.add_apply]
  ring

end WP.V5.Stage1.HTMoments
