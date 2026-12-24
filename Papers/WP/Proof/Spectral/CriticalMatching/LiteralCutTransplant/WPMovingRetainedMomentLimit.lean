import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingGoodMomentLower
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeTailMoment
import Papers.WP.Proof.Spectral.Hecke.Scalar.MovingTestLimit

/-! The original retained-pants lower limit in the p>1 moment regime. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open WP WP.External Filter Set MeasureTheory Asymptotics
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open scoped _root_.Topology

universe u v w

private theorem moving_pair_coefficient_ratio (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ))) :
    Tendsto (fun g => ((n g:ℝ)*(n g-1)/g)/(cuspScale g (n g))^2) atTop (𝓝 1) := by
  have hN := weak_moving_cusps_tendsto n hPos hLog
  have hNinv : Tendsto (fun g => (n g:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hNinv
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),hN.eventually (eventually_ge_atTop (1:ℕ))] with g hg hng
  have hg₀ : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀ : 0<(n g:ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [cuspScale,Function.comp_apply]
  rw [div_pow,Real.sq_sqrt hg₀.le]
  field_simp [hg₀.ne',hn₀.ne']

/-- The retained original physical deficit has the required p>1 normalized
lower limit from the quantitative first/pair retention estimates of (K.27).
The first and second moments refer to a single original finite cuff family
at each surface and all physical thresholds. -/
theorem wp_moving_retained_pants_rpow_liminf
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (hMeas : ∀ᶠ g in atTop, Measurable (fun X => retainedPantsPhysicalDeficit H (C g X)))
    (L : ℕ → ℝ) (hL : Tendsto L atTop (𝓝 0)) (Cpair : ℝ) (p : ℝ) (hp : 1<p)
    (hEst : ∀ᶠ g in atTop, ∀ t∈Ioo ((cuspScale g (n g))^2) (1/4:ℝ),
      Integrable (fun X => (retainedPantsPhysicalCount H (C g X) t:ℝ)) (wpProbability G g (n g)) ∧
      Integrable (fun X => ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ))
        (wpProbability G g (n g)) ∧
      ((1-L g)*((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*edgeProfileTailLength t ≤
        ∫ X, (retainedPantsPhysicalCount H (C g X) t:ℝ) ∂wpProbability G g (n g)) ∧
      ((∫ X, ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ) ∂wpProbability G g (n g)) ≤
        Cpair*(cuspScale g (n g))^4/t^2)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ g in atTop,
      edgeIntensityConstant*(∫ y in Ici (0:ℝ), edgeProfile y^p)-ε ≤
        (∫ X, (retainedPantsPhysicalDeficit H (C g X))^p ∂wpProbability G g (n g))/
          (cuspScale g (n g))^2 := by
  let c := fun g => cuspScale g (n g)
  let b := fun g => (c g)^2
  let α := fun g => (n g:ℝ)*(n g-1)/g
  let P₀ := ∫ y in Ici (0:ℝ), edgeProfile y^p
  let Main (g : ℕ) :=
    (1-L g)*(α g/b g)*edgeIntensityConstant*
      ∫ t in Ioo (b g) (1/4:ℝ), p*t^(p-1)*edgeProfileTailLength t
  let Error (g : ℕ) := ((p*Cpair)/2)*(b g*∫ t in Ioo (b g) (1/4:ℝ), t^(p-3))
  have hbL : Tendsto b atTop (𝓝 0) := by
    simpa only [b,c,zero_pow (by decide : (2:ℕ)≠0)] using hc.pow 2
  have hbR : Tendsto b atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbL,hPos.mono fun g hg => sq_pos_of_pos hg⟩
  have hα : Tendsto (fun g => α g/b g) atTop (𝓝 1) := moving_pair_coefficient_ratio n hPos hLog
  have hProd := (((tendsto_const_nhds (x:=(1:ℝ))).sub hL).mul hα).mul_const edgeIntensityConstant
  have hMain : Tendsto Main atTop (𝓝 (edgeIntensityConstant*P₀)) := by
    simpa only [Main,P₀,sub_zero,mul_one,one_mul,Function.comp_apply] using
      hProd.mul ((actual_edge_tail_weighted_moment_tendsto p hp).comp hbR)
  have hError : Tendsto Error atTop (𝓝 0) := by
    simpa only [Error,mul_zero,Function.comp_apply] using
      ((actual_edge_lower_pair_error_tendsto p hp).comp hbR).const_mul ((p*Cpair)/2)
  have hLow := hMain.sub hError
  rw [sub_zero] at hLow
  intro ε hε
  have he := hLow.eventually (lt_mem_nhds (sub_lt_self (edgeIntensityConstant*P₀) hε))
  filter_upwards [he,hPos,hbL.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    hMeas,hEst,eventually_ge_atTop (2:ℕ)] with g hg hcg hB hm hI hg₂
  have hb₀ : 0<b g := sq_pos_of_pos hcg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hn : 0<n g := by
    by_contra! h
    have hz : n g=0 := by omega
    simp only [cuspScale,hz,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hInt := wp_retained_pants_moment_lower_K27 H hs hn (C g) hm p (b g) (c g) (α g) (L g) Cpair
    (zero_lt_one.trans hp) hb₀ hB
    (fun t ht => (hI t ht).1) (fun t ht => (hI t ht).2.1)
    (fun t ht => (hI t ht).2.2.1) (fun t ht => (hI t ht).2.2.2)
  have hI' := div_le_div_of_nonneg_right hInt hb₀.le
  calc
    _ ≤ Main g-Error g := hg.le
    _ ≤ _ := by
      convert hI' using 1
      dsimp only [Main,Error,b]
      field_simp [hcg.ne']

end WP.V5.Stage1.LiteralCutTransplant
