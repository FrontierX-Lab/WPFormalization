import Papers.WP.Proof.Spectral.OperatorFormCore.UnboundedIsolatedReduction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

noncomputable section
set_option autoImplicit false

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A sequence of separated unit domain vectors with residual tending to zero
forces a real point into the literal essential spectrum of this same operator. -/
theorem mem_essentialRealSpectrum_of_separated_approximate_eigenvectors
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (value : ℝ) (u : ℕ → A.domain) (hUnit : ∀ n, ‖(u n : H)‖ = 1)
    {gap : ℝ} (hGap : 0 < gap) (hSep : ∀ n m, n ≠ m → gap ≤ dist (u n : H) (u m : H))
    (hResidual : Tendsto (fun n => A (u n) - (value : ℂ) • (u n : H)) atTop (𝓝 0)) :
    value ∈ essentialRealSpectrum A := by
  let d (n : ℕ) := A (u n) - (value : ℂ) • (u n : H)
  have hClm (C : H →L[ℂ] H) : Tendsto (fun n => C (d n)) atTop (𝓝 0) := by
    have h := (C.continuous.continuousAt : ContinuousAt C 0).tendsto.comp hResidual
    simpa only [Function.comp_def, map_zero] using h
  have hReal : value ∈ realSpectrum A := by
    intro hR
    obtain ⟨R, _, hLeft⟩ := hR
    have hU : Tendsto (fun n => (u n : H)) atTop (𝓝 0) :=
      (hClm R).congr' (Eventually.of_forall fun n => hLeft (u n))
    have hN : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hUnit, norm_zero] using hU.norm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hN)
  refine ⟨hReal, ?_⟩
  rintro ⟨_, hFinite, hIso⟩
  let W := eigenspace A value
  let : FiniteDimensional ℂ W := hFinite
  let : ProperSpace W := FiniteDimensional.proper ℂ W
  have hValue : 0 ≤ value := nonnegative_selfAdjoint_realSpectrum_subset A hA hClosed hPos hReal
  obtain ⟨P, C, hW, hFactor⟩ := exists_isolated_unbounded_spectral_reduction A hA hClosed hPos hValue hIso
  let v (n : ℕ) : W := ⟨P (u n : H), hW (u n : H)⟩
  have hBall (n : ℕ) : v n ∈ closedBall (0 : W) ‖P‖ := by
    have h := P.le_opNorm (u n : H)
    change dist (v n) 0 ≤ ‖P‖
    rw [dist_zero_right]
    change ‖P (u n : H)‖ ≤ ‖P‖
    simpa only [hUnit, mul_one] using h
  obtain ⟨a, _, φ, hφ, hv⟩ := tendsto_subseq_of_bounded isBounded_closedBall hBall
  have hv' : Tendsto (fun n => P (u (φ n) : H)) atTop (𝓝 (a : H)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hv
  have he : Tendsto (fun n => C (d (φ n))) atTop (𝓝 0) := (hClm C).comp hφ.tendsto_atTop
  have hu : Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 (a : H)) := by
    have h := he.add hv'
    rw [zero_add] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by
      change C (d (φ n)) + P (u (φ n) : H) = (u (φ n) : H)
      rw [← hFactor (u (φ n)), sub_add_cancel]
  have hSucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n, fun k hk => hk.trans (Nat.le_succ k)⟩
  have hu' : Tendsto (fun n => (u (φ (n + 1)) : H)) atTop (𝓝 (a : H)) := hu.comp hSucc
  have hd : Tendsto (fun n => dist (u (φ n) : H) (u (φ (n + 1)) : H)) atTop (𝓝 0) := by
    simpa only [dist_self] using hu.dist hu'
  have hz : gap ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hd
    (fun n => hSep _ _ (hφ (Nat.lt_succ_self n)).ne)
  exact (not_le_of_gt hGap) hz

end WP.V5.Spectral.OperatorFormCore
