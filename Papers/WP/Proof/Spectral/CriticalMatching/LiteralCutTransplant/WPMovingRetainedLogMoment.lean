import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingGoodMomentLower
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeTailMoment
import Papers.WP.Proof.Spectral.ActualMovingTests.ScaleRegime

/-! The exact logarithmic retained-pants lower estimate of §16.3. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open WP WP.External Filter Set MeasureTheory Asymptotics
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open scoped _root_.Topology

universe u v w

open Real

private theorem moving_pair_normalized_eq (g j : ℕ) (hg : 0 < g) (hj : 0 < j) :
    ((j:ℝ)*(j-1)/g)/(cuspScale g j)^2 = 1-(j:ℝ)⁻¹ := by
  have hg₀ : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have hm₀ : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  rw [cuspScale,div_pow,sq_sqrt hg₀.le]
  field_simp [hg₀.ne',hm₀.ne']

/-- The original retained single-pants coefficient matches the exact logarithmic
main term with an error tending to zero, using the source quantitative loss. -/
theorem moving_retention_coefficient_log_error (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (L : ℕ → ℝ) (A ρ : ℝ) (hρ : 0<ρ)
    (hLoss : ∀ᶠ g : ℕ in atTop, 0≤L g ∧ L g≤A/(g:ℝ)^ρ) :
    Tendsto (fun g : ℕ =>
      (1-(1-L g)*(((n g:ℝ)*(n g-1)/g)/(cuspScale g (n g))^2)) *
        log (1/(cuspScale g (n g))^2)) atTop (𝓝 0) := by
  let c := fun g => cuspScale g (n g)
  let b := fun g => (c g)^2
  let Q := fun g : ℕ => (1-L g)*(((n g:ℝ)*(n g-1)/g)/b g)
  let ℓ := fun g => log (1/b g)
  have hB : Tendsto b atTop (𝓝 0) := by
    simpa only [b,c,zero_pow (by decide : (2:ℕ)≠0)] using hc.pow 2
  have hcast : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRate (q : ℝ) (hq : 0<q) :
      Tendsto (fun g : ℕ => log (g:ℝ)/(g:ℝ)^q) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero.comp hcast
  have hUpper : Tendsto (fun g : ℕ => A*(log (g:ℝ)/(g:ℝ)^ρ)+log (g:ℝ)/(g:ℝ)^(1/4:ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using
      ((hRate ρ hρ).const_mul A).add (hRate (1/4) (by norm_num))
  have hLossLt : ∀ᶠ g : ℕ in atTop, L g≤1 := by
    have hSmall : Tendsto (fun g : ℕ => A/((g:ℝ)^ρ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
        (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hρ).comp hcast)).const_mul A
    filter_upwards [hLoss,hSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with g hg hs
    exact hg.2.trans hs.le
  have hBounds : ∀ᶠ g : ℕ in atTop,
      0≤(1-Q g)*ℓ g ∧
      (1-Q g)*ℓ g≤A*(log (g:ℝ)/(g:ℝ)^ρ)+log (g:ℝ)/(g:ℝ)^(1/4:ℝ) := by
    filter_upwards [hPos,hB.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      eventually_ge_atTop (1:ℕ),weak_moving_cusps_quarter_lower n hPos hLog,
      hLoss,hLossLt] with g hcg hbg hg hquarter hL hL₁
    have hg₀ : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
    have hg₁ : 1≤(g:ℝ) := by exact_mod_cast hg
    have hgn : 0<(g:ℝ)^(1/4:ℝ) := rpow_pos_of_pos hg₀ _
    have hn₀ : 0<(n g:ℝ) := hgn.trans_le hquarter
    have hn₁ : 1≤(n g:ℝ) := by
      have hn : 0<n g := Nat.cast_pos.mp hn₀
      exact_mod_cast hn
    have hb₀ : 0<b g := sq_pos_of_pos hcg
    have hbEq : b g=(n g:ℝ)^2/g := by
      dsimp only [b,c,cuspScale]
      rw [div_pow,sq_sqrt hg₀.le]
    have hQEq : Q g=(1-L g)*(1-(n g:ℝ)⁻¹) := by
      change (1-L g)*(((n g:ℝ)*(n g-1)/g)/(cuspScale g (n g))^2)=_
      rw [moving_pair_normalized_eq g (n g) (by omega) (Nat.cast_pos.mp hn₀)]
    have hℓ₀ : 0≤ℓ g := log_nonneg ((le_div_iff₀ hb₀).mpr (by simpa only [one_mul] using hbg.le))
    have hℓG : ℓ g≤log (g:ℝ) := by
      change log (1/b g)≤log (g:ℝ)
      rw [hbEq,one_div_div,log_div hg₀.ne' (pow_ne_zero 2 hn₀.ne')]
      exact sub_le_self _ (log_nonneg (one_le_pow₀ hn₁))
    have hninv₀ : 0≤(n g:ℝ)⁻¹ := inv_nonneg.mpr hn₀.le
    have hLossQ₀ : 0≤1-Q g := by
      rw [hQEq]
      have hProd := mul_nonneg (sub_nonneg.mpr hL₁) hninv₀
      nlinarith only [hProd,hL.1]
    have hLossQ : 1-Q g≤L g+(n g:ℝ)⁻¹ := by
      rw [hQEq]
      nlinarith only [mul_nonneg hL.1 hninv₀]
    refine ⟨mul_nonneg hLossQ₀ hℓ₀,?_⟩
    calc
      _ ≤ (L g+(n g:ℝ)⁻¹)*ℓ g := mul_le_mul_of_nonneg_right hLossQ hℓ₀
      _ ≤ (L g+(n g:ℝ)⁻¹)*log (g:ℝ) :=
        mul_le_mul_of_nonneg_left hℓG (add_nonneg hL.1 hninv₀)
      _ ≤ (A/(g:ℝ)^ρ+((g:ℝ)^(1/4:ℝ))⁻¹)*log (g:ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (add_le_add hL.2 (inv_anti₀ hgn hquarter)) (log_nonneg hg₁)
      _ = _ := by ring
  exact squeeze_zero' (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2) hUpper

/-- The original retained physical deficit has the sharp logarithmic
lower bound with a bounded normalized error. The literal first/pair
count estimates refer to the same cuff family throughout the window. -/
theorem wp_moving_retained_pants_log_lower
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (hMeas : ∀ᶠ g in atTop, Measurable (fun X => retainedPantsPhysicalDeficit H (C g X)))
    (L : ℕ → ℝ) (A ρ Cpair : ℝ) (hρ : 0<ρ) (hP : 0≤Cpair)
    (hLoss : ∀ᶠ g : ℕ in atTop, 0≤L g ∧ L g≤A/(g:ℝ)^ρ)
    (hEst : ∀ᶠ g in atTop, ∀ t∈Ioo ((cuspScale g (n g))^2) (1/4:ℝ),
      Integrable (fun X => (retainedPantsPhysicalCount H (C g X) t:ℝ)) (wpProbability G g (n g)) ∧
      Integrable (fun X => ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ))
        (wpProbability G g (n g)) ∧
      ((1-L g)*((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*edgeProfileTailLength t ≤
        ∫ X, (retainedPantsPhysicalCount H (C g X) t:ℝ) ∂wpProbability G g (n g)) ∧
      ((∫ X, ((retainedPantsPhysicalCount H (C g X) t).descFactorial 2:ℝ) ∂wpProbability G g (n g)) ≤
        Cpair*(cuspScale g (n g))^4/t^2)) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ g : ℕ in atTop,
      edgeIntensityConstant*log (1/(cuspScale g (n g))^2)-D ≤
        (∫ X, retainedPantsPhysicalDeficit H (C g X) ∂wpProbability G g (n g))/
          (cuspScale g (n g))^2 := by
  let c := fun g => cuspScale g (n g)
  let b := fun g => (c g)^2
  let α := fun g => (n g:ℝ)*(n g-1)/g
  let Q := fun g => (1-L g)*(α g/b g)
  have hbL : Tendsto b atTop (𝓝 0) := by
    simpa only [b,c,zero_pow (by decide : (2:ℕ)≠0)] using hc.pow 2
  have hbR : Tendsto b atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbL,hPos.mono fun _ hg => sq_pos_of_pos hg⟩
  obtain ⟨E,hE,hLogBound⟩ := actual_edge_tail_weighted_log_moment
  have hLossLt : ∀ᶠ g : ℕ in atTop, L g≤1 := by
    have hSmall : Tendsto (fun g : ℕ => A/((g:ℝ)^ρ)) atTop (𝓝 0) := by
      have hG : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
        (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hρ).comp hG)).const_mul A
    filter_upwards [hLoss,hSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with g hg hs
    exact hg.2.trans hs.le
  have hRate := moving_retention_coefficient_log_error n hc hPos hLog L A ρ hρ hLoss
  have hδ := hRate.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hκ : 0<edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  refine ⟨edgeIntensityConstant*(E+1)+Cpair/2,by positivity,?_⟩
  filter_upwards [hPos,hbL.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    hMeas,hEst,eventually_ge_atTop (2:ℕ),hbR.eventually hLogBound,hδ,hLoss,hLossLt]
    with g hcg hB hm hI hg₂ hApprox hLossLog hL hL₁
  have hb₀ : 0<b g := sq_pos_of_pos hcg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hn : 0<n g := by
    by_contra! h
    have hz : n g=0 := by omega
    simp only [cuspScale,hz,Nat.cast_zero,zero_div,lt_irrefl] at hcg
  have hnR : 1≤(n g:ℝ) := by exact_mod_cast hn
  have hinv₀ : 0≤(n g:ℝ)⁻¹ := by positivity
  have hinv₁ : (n g:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hnR
  have hQEq : Q g=(1-L g)*(1-(n g:ℝ)⁻¹) := by
    change (1-L g)*(((n g:ℝ)*(n g-1)/g)/(cuspScale g (n g))^2)=_
    rw [moving_pair_normalized_eq g (n g) (by omega) hn]
  have hQ₀ : 0≤Q g := by rw [hQEq]; exact mul_nonneg (sub_nonneg.mpr hL₁) (sub_nonneg.mpr hinv₁)
  have hQ₁ : Q g≤1 := by
    rw [hQEq]
    exact (mul_le_mul (by linarith : 1-L g≤1) (by linarith : 1-(n g:ℝ)⁻¹≤1)
      (sub_nonneg.mpr hinv₁) (by norm_num)).trans_eq (one_mul 1)
  have hInt := wp_retained_pants_moment_lower_K27 H hs hn (C g) hm 1 (b g) (c g) (α g) (L g) Cpair
    one_pos hb₀ hB
    (fun t ht => (hI t ht).1) (fun t ht => (hI t ht).2.1)
    (fun t ht => (hI t ht).2.2.1) (fun t ht => (hI t ht).2.2.2)
  norm_num only [sub_self,Real.rpow_zero,mul_one,one_mul,Real.rpow_one,
    show (1:ℝ)-3= -2 by norm_num] at hInt
  have hI' := div_le_div_of_nonneg_right hInt hb₀.le
  let I := ∫ t in Ioo (b g) (1/4:ℝ), edgeProfileTailLength t
  let ℓ := log (1/b g)
  have hIlo : ℓ-E≤I := by
    have he := (abs_le.mp hApprox).1
    dsimp only [I,ℓ]
    linarith only [he]
  have hQlog : Q g*ℓ ≥ ℓ-1 := by
    change (1-Q g)*ℓ<1 at hLossLog
    nlinarith only [hLossLog]
  have hSharp : ℓ-(E+1)≤Q g*I := by
    have hMul := mul_le_mul_of_nonneg_left hIlo hQ₀
    have hErr := mul_le_mul_of_nonneg_right hQ₁ hE.le
    nlinarith only [hMul,hErr,hQlog]
  have hPair : Cpair/2*(1-4*b g)≤Cpair/2 := by
    apply mul_le_of_le_one_right (by positivity)
    linarith only [hb₀]
  have hMain :
      edgeIntensityConstant*(Q g*I)-Cpair/2*(1-4*b g) ≤
        (∫ X, retainedPantsPhysicalDeficit H (C g X) ∂wpProbability G g (n g))/b g := by
    convert hI' using 1
    dsimp only [I,Q,b]
    have hPairEq := actual_edge_lower_pair_error_at_one (b g) hb₀ hB
    rw [←hPairEq]
    dsimp only [b]
    field_simp [hcg.ne']
  have hκI := mul_le_mul_of_nonneg_left hSharp hκ.le
  dsimp only [ℓ] at hκI
  change edgeIntensityConstant*log (1/b g)-(edgeIntensityConstant*(E+1)+Cpair/2)≤_
  linarith only [hκI,hPair,hMain]

#print axioms moving_retention_coefficient_log_error
#print axioms wp_moving_retained_pants_log_lower
end WP.V5.Stage1.LiteralCutTransplant
