import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedTrial
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedMomentLimit
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedLogMoment
import Papers.WP.Proof.Spectral.Hecke.Scalar.BoundedRealPowerTransfer

/-! The retained lower bound is transferred pointwise before taking WP
expectations, as in the last step of Appendix K.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open WP WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.SharpFirstMoment
open WP.V5.Task2.CriticalMoving.Wrappers
open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology NNReal

universe u v w

/-- The original deterministic retained-to-actual comparison loses
arbitrarily little after normalization in every moment p≥1. -/
theorem wp_moving_actual_moment_ge_retained
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hA : CompleteAmbient A} {B : SourceBundle A hA} {W : ClassicalWPSource B}
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ) (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (hMeas : ∀ᶠ g in atTop, Measurable (fun X => retainedPantsPhysicalDeficit H (C g X)))
    (hTransfer : ∀ ε : ℝ, 0<ε → ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _=>0),
      retainedPantsPhysicalDeficit H (C g X) ≤
        (1/4-sourceActualGap W hG g (n g) X)+ε*(cuspScale g (n g))^2)
    (p : ℝ) (hp : 1≤p) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ g in atTop,
      (∫ X, (retainedPantsPhysicalDeficit H (C g X))^p ∂wpProbability G g (n g))/
        (cuspScale g (n g))^2 ≤
      (∫ X, (1/4-sourceActualGap W hG g (n g) X)^p ∂wpProbability G g (n g))/
        (cuspScale g (n g))^2+ε := by
  intro ε hε
  have hp₀ : 0<p := zero_lt_one.trans_le hp
  let δ := ε/p
  have hδ : 0<δ := div_pos hε hp₀
  filter_upwards [hTransfer δ hδ,hMeas,hPos,eventually_ge_atTop (2:ℕ)] with g hGt hFm hCg hg
  let c := cuspScale g (n g)
  let Ω := G.Moduli g (n g) (fun _=>0)
  let μ := wpProbability G g (n g)
  let F (X : Ω) := retainedPantsPhysicalDeficit H (C g X)
  let D (X : Ω) := 1/4-sourceActualGap W hG g (n g) X
  have hc : 0<c^2 := sq_pos_of_pos hCg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hn : 0<n g := by
    by_contra! h
    have hz : n g=0 := by omega
    simp only [cuspScale,hz,Nat.cast_zero,zero_div,lt_irrefl] at hCg
  let _ : IsProbabilityMeasure μ := positive_cusps_probability G g (n g) hs (by omega)
  have hGap : sourceActualGap W hG g (n g) = firstGap ∘ sourceActualPoint W hG Q g (n g) :=
    funext (positive_cusp_source_gap_eq_firstGap hG Q g (n g) hs hn)
  have hDm : Measurable D := by
    dsimp only [D]
    rw [hGap]
    exact measurable_const.sub (firstGap_measurable.comp (sourceActualPoint_measurable W hG Q g (n g)))
  have hDn (X : Ω) : D X∈Icc (0:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := firstGap_bounds (sourceActualPoint W hG Q g (n g) X)
    change 0≤(1/4-sourceActualGap W hG g (n g) X) ∧ (1/4-sourceActualGap W hG g (n g) X)≤1
    rw [congrFun hGap X]
    simp only [Function.comp_apply]
    exact ⟨sub_nonneg.mpr h2,by linarith only [h1]⟩
  have hFn (X : Ω) : F X∈Icc (0:ℝ) 1 := by
    let m : ℝ≥0 := (C g X).sup (fun γ => Real.toNNReal (1/4-modelEnergy (H.length γ)))
    have hm : m≤1 := Finset.sup_le fun γ _ => Real.toNNReal_le_iff_le_coe.mpr (by
      have h := (actual_model_energy_range ⟨H.length γ,H.length_pos γ⟩).1.le
      change 1/4-modelEnergy (H.length γ)≤1
      linarith only [h])
    exact ⟨NNReal.coe_nonneg m,by exact_mod_cast hm⟩
  have hI := bounded_probability_rpow_le_add_of_le_add μ F D p (δ*c^2) hFm hDm hp
    (mul_nonneg hδ.le hc.le) hFn hDn hGt
  have h := div_le_div_of_nonneg_right hI hc.le
  rw [add_div] at h
  have hE : p*(δ*c^2)/c^2=ε := by
    rw [←mul_assoc,mul_div_cancel_right₀ _ hc.ne']
    exact mul_div_cancel₀ ε hp₀.ne'
  rw [hE] at h
  exact h

end WP.V5.Stage1.LiteralCutTransplant
