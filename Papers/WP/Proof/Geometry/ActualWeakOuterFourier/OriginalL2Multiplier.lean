import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderH1TraceBound

/-! A bounded real multiplier preserves the original L2 convergence and
the squared integral. This is used for the actual physical Fermi weights. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar

theorem bounded_multiplier_L2_tendsto {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (phi : X → ℝ) (hphi : MemLp phi ∞ mu)
    (seq : ℕ → X → ℂ) (f : X → ℂ)
    (hc : Tendsto (fun n => eLpNorm (seq n - f) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (phi • seq n - phi • f) 2 mu) atTop (𝓝 0) := by
  have hmult := ENNReal.Tendsto.const_mul hc (Or.inr hphi.eLpNorm_ne_top)
  simp only [mul_zero] at hmult
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmult
  · exact Eventually.of_forall (fun _ => bot_le)
  · apply Eventually.of_forall
    intro n
    have heq : phi • seq n - phi • f = phi • (seq n - f) := by
      ext x
      simp only [Pi.sub_apply, smul_sub]
    rw [heq]
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)

theorem bounded_multiplier_L2_square_integrable {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (phi : X → ℝ) (hphi : MemLp phi ∞ mu)
    (f : X → ℂ) (hf : MemLp f 2 mu) :
    Integrable (fun x => phi x ^ 2 * ‖f x‖ ^ 2) mu := by
  have hp : MemLp (phi • f) 2 mu := hphi.smul hf
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  convert hi using 1
  funext x
  simp only [Pi.smul_apply', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem bounded_multiplier_L2_square_integral_tendsto {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (phi : X → ℝ) (hphi : MemLp phi ∞ mu)
    (seq : ℕ → X → ℂ) (f : X → ℂ)
    (hs : ∀ n, MemLp (seq n) 2 mu) (hf : MemLp f 2 mu)
    (hc : Tendsto (fun n => eLpNorm (seq n - f) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, phi x ^ 2 * ‖seq n x‖ ^ 2 ∂mu) atTop
      (𝓝 (∫ x, phi x ^ 2 * ‖f x‖ ^ 2 ∂mu)) := by
  have hnorm := L2_lpNorm_tendsto_of_eLpNorm_sub mu
    (fun n => phi • seq n) (phi • f) (fun n => hphi.smul (hs n)) (hphi.smul hf)
      (bounded_multiplier_L2_tendsto mu phi hphi seq f hc)
  have heq (g : X → ℂ) (hg : MemLp g 2 mu) :
      lpNorm (phi • g) 2 mu ^ 2 = ∫ x, phi x ^ 2 * ‖g x‖ ^ 2 ∂mu := by
    rw [L2_lpNorm_square_integral mu _ (hphi.smul hg)]
    congr 1
    funext x
    simp only [Pi.smul_apply', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hfn (n : ℕ) := heq (seq n) (hs n)
  have hff := heq f hf
  simpa only [hfn, hff] using hnorm.pow 2

end WP.V5.Stage1.FermiCollar
