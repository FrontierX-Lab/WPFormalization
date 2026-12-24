import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.FixedDensityLimit

/-! The resulting actual fixed-type per-area waist-count limits of (X.2).
They give the unscreened comparison in the first line of (X.3). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped Topology
universe u v w z

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.RandomGeometry WP.V5.Stage1.PositivePlanar WP.V5.Local.ParabolicMean

private lemma prelimit_cap_waist_density_continuous (P : PsiTheory) (g n k : ℕ) :
    Continuous (prelimitCapWaistDensity P g n k) := by
  let V := physicalArea g n * volumeModel P g n
  let a := (n.choose k : ℝ)
  have h : Continuous (fun L : ℝ => a * L * oneBoundaryEnd P 0 k L * oneBoundaryEnd P g (n - k) L) := by
    unfold oneBoundaryEnd boundaryVolumeModel
    fun_prop
  exact h.div_const V

variable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)

include T MI in
/-- The finite-genus actual k-cusp waist count under WP, rescaled by
physical area, converges to the integral of the exact limiting density.
The upper endpoint can be the original (X.3) cutoff h*A_k. -/
theorem actual_fixed_cap_waist_count_mean_tendsto (gs ns : ℕ → ℕ)
    (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (j : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun m =>
      (∫ X : G.Moduli (gs m) (ns m) (fun _ => 0), (H.planarCount X (j + 2) R : ℝ)
        ∂wpProbability G (gs m) (ns m)) / physicalArea (gs m) (ns m))
      atTop (𝓝 (∫ L in 0..R, localCapWaistDensity P G lam j L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hRp : 0 < R + 1 := by linarith
  let δ := ε / (R + 1)
  have hδ : 0 < δ := div_pos hε hRp
  filter_upwards [hg.eventually_ge_atTop 2,
    actual_fixed_cap_waist_density_uniform P G gs ns hs hg lam hlam hd j R hR δ hδ]
    with m hgm hm
  rw [actual_fixed_cap_waist_count_mean P G H T MI _ _ _ hgm (by omega) R hR, Real.dist_eq,
    ← intervalIntegral.integral_sub
      ((prelimit_cap_waist_density_continuous P (gs m) (ns m) (j + 2)).intervalIntegrable _ _)
      ((local_cap_waist_density_continuousOn P G lam hlam.le j).mono (by
        rw [uIcc_of_le hR]
        exact Icc_subset_Ici_self)).intervalIntegrable, ← Real.norm_eq_abs]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R) (C := δ)
    (f := fun L => prelimitCapWaistDensity P (gs m) (ns m) (j + 2) L -
      localCapWaistDensity P G lam j L) (by
      intro L hL
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le hR] at hL
      exact (hm L ⟨hL.1.le, hL.2⟩).le)
  apply hbound.trans_lt
  rw [sub_zero, abs_of_nonneg hR]
  calc
    δ * R < δ * (R + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ _ hRp.ne'

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
