import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace WP.Analysis

private abbrev leftInsert : ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.inl ℝ ℂ ℂ

/-- Differentiate a compactly supported parameter integral in the first
variable. The weight only needs to be continuous on the fixed compact set. -/
theorem hasFDerivAt_weighted_compact_parameter_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (g : ℂ → ℝ) (hg : ContinuousOn g K) (k : ℂ × ℂ → E)
    (hk : ContDiffOn ℝ ∞ k (U ×ˢ V)) (x : ℂ) (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ w in K, g w • k (z, w))
      (∫ w in K, g w • (fderiv ℝ k (x, w)).comp leftInsert) x := by
  let D : ℂ × ℂ → (ℂ →L[ℝ] E) := fun p => (fderiv ℝ k p).comp leftInsert
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ V) :=
    (hk.fderiv_of_isOpen (hU.prod hV) (by simp)).clm_comp contDiffOn_const
  have hSlice (z : ℂ) (hz : z ∈ U) :
      ContinuousOn (fun w => g w • k (z, w)) K :=
    hg.smul (hk.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw => ⟨hz, hKV hw⟩))
  have hDSlice (z : ℂ) (hz : z ∈ U) :
      ContinuousOn (fun w => g w • D (z, w)) K :=
    hg.smul (hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw => ⟨hz, hKV hw⟩))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hClosed : closedBall x (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hC : ContinuousOn (fun p : ℂ × ℂ => g p.2 • D p) (closedBall x (r / 2) ×ˢ K) :=
    (hg.comp continuous_snd.continuousOn (fun p hp => hp.2)).smul
      (hD.continuousOn.mono (fun p hp => ⟨hClosed hp.1, hKV hp.2⟩))
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x (r / 2)).prod hK).exists_bound_of_continuousOn hC
  have hInt (z : ℂ) (hz : z ∈ U) : Integrable (fun w => g w • k (z, w)) (volume.restrict K) :=
    (hSlice z hz).integrableOn_compact hK
  have hNear : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
  have hMeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun w => g w • k (z, w)) (volume.restrict K) :=
    hNear.mono (fun z hz => (hInt z hz).aestronglyMeasurable)
  have hDerMeas : AEStronglyMeasurable (fun w => g w • D (x, w)) (volume.restrict K) :=
    ((hDSlice x hx).integrableOn_compact hK).aestronglyMeasurable
  have hBound : ∀ᵐ w ∂volume.restrict K, ∀ z ∈ ball x (r / 2), ‖g w • D (z, w)‖ ≤ M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    exact fun z hz => hM (z, w) ⟨ball_subset_closedBall hz, hw⟩
  have hBoundInt : Integrable (fun _ : ℂ => M) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hDeriv : ∀ᵐ w ∂volume.restrict K, ∀ z ∈ ball x (r / 2),
      HasFDerivAt (fun a => g w • k (a, w)) (g w • D (z, w)) z := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    intro z hz
    have hp : (z, w) ∈ U ×ˢ V := ⟨hClosed (ball_subset_closedBall hz), hKV hw⟩
    have h := ((hk (z, w) hp).contDiffAt ((hU.prod hV).mem_nhds hp)).differentiableAt (by simp)
    have hLin : HasFDerivAt (fun a : ℂ => (a, w)) leftInsert z := by
      simpa only [leftInsert, id_eq, ContinuousLinearMap.inl] using
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)
    exact (h.hasFDerivAt.comp z hLin).const_smul (g w)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x (half_pos hr))
    hMeas (hInt x hx) hDerMeas hBound hBoundInt hDeriv

private theorem contDiffOn_weighted_compact_parameter_integral_nat
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (g : ℂ → ℝ) (hg : ContinuousOn g K) :
    ∀ n : ℕ, ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ∀ k : ℂ × ℂ → E, ContDiffOn ℝ ∞ k (U ×ˢ V) →
        ContDiffOn ℝ (n : ℕ∞ω) (fun z => ∫ w in K, g w • k (z, w)) U := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ k hk
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    have hd := hasFDerivAt_weighted_compact_parameter_integral hU hV hK hKV g hg k hk x hx
    exact hd.continuousAt.continuousWithinAt
  | succ n ih =>
    intro E _ _ _ k hk
    let D : ℂ × ℂ → (ℂ →L[ℝ] E) := fun p => (fderiv ℝ k p).comp leftInsert
    have hD : ContDiffOn ℝ ∞ D (U ×ˢ V) :=
      (hk.fderiv_of_isOpen (hU.prod hV) (by simp)).clm_comp contDiffOn_const
    have hDiff (x : ℂ) (hx : x ∈ U) :=
      hasFDerivAt_weighted_compact_parameter_integral hU hV hK hKV g hg k hk x hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hDiff x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (ℂ →L[ℝ] E) D hD).congr fun x hx => (hDiff x hx).fderiv

/-- Joint smoothness on two open sets gives smooth parameter dependence after
integration over an arbitrary fixed compact subset of the second open set. -/
theorem contDiffOn_weighted_compact_parameter_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (g : ℂ → ℝ) (hg : ContinuousOn g K) (k : ℂ × ℂ → E)
    (hk : ContDiffOn ℝ ∞ k (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun z => ∫ w in K, g w • k (z, w)) U := by
  rw [contDiffOn_infty]
  exact fun n => contDiffOn_weighted_compact_parameter_integral_nat hU hV hK hKV g hg n E k hk

end WP.Analysis
