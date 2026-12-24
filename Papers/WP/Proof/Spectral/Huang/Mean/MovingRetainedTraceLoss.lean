import Papers.WP.Proof.Spectral.Huang.Mean.ExpectedTraceBridges
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalMeanRates
import Papers.WP.Proof.Spectral.ActualMovingTests.Subpower
import Papers.WP.Proof.Spectral.Huang.Mean.SmoothTraceSequenceObjects
import Papers.WP.Proof.Spectral.V5NumericalDefinitions

/-! Deleting the retained masses for the moving spectral statistics in (K.5).
A nonnegative smooth majorant controls the loss through its weighted trace. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Spectral.CriticalMeanProof

open WP.External WP.V5.Local.WPSource CriticalCountProof DetectorProof WP.V5.Task2.CriticalMoving
open Set Filter Real Finset MeasureTheory Asymptotics
open scoped _root_.Topology

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)

/-- Pointwise inequalities on the original same-surface spectral sum. Both
absolute values and the unweighting error are controlled by the retained
sum of a majorant. -/
theorem actual_moving_retained_trace_majorant
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L)
    (hε : 0 < ε) (hεq : ε < 1/4) (ψ Φ : ℝ → ℝ)
    (hDom : ∀ ell : ℝ, 0 < ell → ell < 1/4 →
      |ψ (exceptionalMultiplier b ell)| ≤ Φ (exceptionalMultiplier b ell))
    (hGap : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-ε < ell → Φ (exceptionalMultiplier b ell) = 0) :
    let ρ := exp (-(2*sqrt ε*L)*(Q:ℝ))
    let U := exceptionalStatistic S b X ψ
    let V := smoothRemovedTrace A B W S R g n (by unfold WP.Stable; omega) X b L Q ψ
    let M := smoothRemovedTrace A B W S R g n (by unfold WP.Stable; omega) X b L Q Φ
    |U| ≤ (1-ρ)⁻¹*M ∧ |V| ≤ (1-ρ)⁻¹*M ∧ |U-V| ≤ (ρ/(1-ρ))*M := by
  dsimp only
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let ρ := exp (-(2*sqrt ε*L)*(Q:ℝ))
  have hρ : 0 < ρ := exp_pos _
  have hρ1 : ρ < 1 := by
    apply exp_lt_one_iff.mpr
    have hL0 : 0 < L := zero_lt_one.trans_le hL
    have hQ0 : 0 < (Q:ℝ) := by exact_mod_cast (show 0<Q by omega)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr hε)) hL0)) hQ0
  have hgapψ (ell : ℝ) (hp : 0 < ell) (ht : ell < 1/4) (hwin : 1/4-ε < ell) :
      ψ (exceptionalMultiplier b ell) = 0 := by
    have h := hDom ell hp ht
    rw [hGap ell hp ht hwin] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have ht : 1/4-ε < (1/4:ℝ) := sub_lt_self _ hε
  let I := (R.finite_below g n X (1/4-ε) ht).toFinset
  let u := exceptionalTerm S b X ψ
  let v := exceptionalTerm S b X Φ
  let m (j : ℕ) := retainedMass A B W S R g n hs X L Q j
  let T := ∑ j ∈ I, |u j|
  let M := ∑ j ∈ I, v j*m j
  have hRow (j : ℕ) (hj : j ∈ I) : |u j| ≤ v j ∧ 0 ≤ m j ∧ m j ≤ 1 ∧ 1-m j ≤ ρ := by
    obtain ⟨ell,he,hel⟩ := (Set.Finite.mem_toFinset _).mp hj
    have hp := S.positive X j ell he
    have hell := hel.trans_lt ht
    have hV := hDom ell hp hell
    have hm := eigen_retained_mass G H A B W S R g n Q hg hn hQ X L ε ell hL hε hεq j he hel
    refine ⟨?_,hm⟩
    simpa only [u,v,exceptionalTerm,he,ite_eq_left (show 0 < ell ∧ ell < 1/4 from ⟨hp,hell⟩)] using hV
  have hTM : (1-ρ)*T ≤ M := by
    unfold T M
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hu,hm,_,hr⟩ := hRow j hj
    have hρm : 1-ρ ≤ m j := by linarith only [hr]
    calc
      _ ≤ m j * |u j| := mul_le_mul_of_nonneg_right hρm (abs_nonneg (u j))
      _ = |u j| * m j := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hu hm
  have hFull : |∑ j ∈ I, u j| ≤ T := abs_sum_le_sum_abs _ _
  have hWeighted : |∑ j ∈ I, u j*m j| ≤ T := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    obtain ⟨_,hm,hm1,_⟩ := hRow j hj
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_of_le_one_right (abs_nonneg _) hm1
  have hError : |(∑ j ∈ I, u j)-(∑ j ∈ I, u j*m j)| ≤ ρ*T := by
    rw [← sum_sub_distrib,show ρ*T=∑ j ∈ I, ρ*|u j| by unfold T; rw [mul_sum]]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    obtain ⟨_,_,hm,hρm⟩ := hRow j hj
    rw [show u j-u j*m j = u j*(1-m j) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm),mul_comm]
    exact mul_le_mul_of_nonneg_right hρm (abs_nonneg _)
  have hRatio : T ≤ (1-ρ)⁻¹*M := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (sub_pos.mpr hρ1)).mpr
    rwa [mul_comm]
  rw [exceptionalStatistic_eq_finite_sum S R b X ψ _ ht hgapψ,
    smoothRemovedTrace_eq_finite_sum A B W S R g n hs X b L Q ψ _ ht hgapψ,
    smoothRemovedTrace_eq_finite_sum A B W S R g n hs X b L Q Φ _ ht hGap]
  refine ⟨hFull.trans hRatio,hWeighted.trans hRatio,?_⟩
  apply hError.trans
  calc
    ρ*T ≤ ρ*((1-ρ)⁻¹*M) := mul_le_mul_of_nonneg_left hRatio hρ.le
    _ = ρ/(1-ρ)*M := by rw [div_eq_mul_inv,mul_assoc]

/-- Expectation-level unweighting, using the integrable weighted majorant.
The unweighted moving count need not be known integrable beforehand. -/
theorem actual_moving_expected_unweighting_from_retained_majorant
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) (hεq : ε < 1/4)
    (ξ ζ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (hDom : ∀ ell : ℝ, 0 < ell → ell < 1/4 →
      let x := exceptionalMultiplier b ell
      |x*ξ x| ≤ x*ζ x)
    (hGap : ∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-ε < ell →
      let x := exceptionalMultiplier b ell
      x*ζ x = 0)
    (hM : Integrable (fun X => smoothRemovedTrace A B W S R g n (by unfold WP.Stable; omega) X b L Q
      (fun x => x*ζ x)) (wpProbability G g n)) :
    let ρ := exp (-(2*sqrt ε*L)*(Q:ℝ))
    let U (X : G.Moduli g n (fun _ => 0)) := exceptionalStatistic S b X (fun x => x*ξ x)
    let V (X : G.Moduli g n (fun _ => 0)) := smoothRemovedTrace A B W S R g n
      (by unfold WP.Stable; omega) X b L Q (fun x => x*ξ x)
    let M (X : G.Moduli g n (fun _ => 0)) := smoothRemovedTrace A B W S R g n
      (by unfold WP.Stable; omega) X b L Q (fun x => x*ζ x)
    Integrable U (wpProbability G g n) ∧ Integrable V (wpProbability G g n) ∧
    |(∫ X, U X ∂wpProbability G g n)-(∫ X, V X ∂wpProbability G g n)| ≤
      (ρ/(1-ρ))*(∫ X, M X ∂wpProbability G g n) := by
  dsimp only
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let ρ := exp (-(2*sqrt ε*L)*(Q:ℝ))
  let U (X : G.Moduli g n (fun _ => 0)) := exceptionalStatistic S b X (fun x => x*ξ x)
  let V (X : G.Moduli g n (fun _ => 0)) := smoothRemovedTrace A B W S R g n hs X b L Q (fun x => x*ξ x)
  let M (X : G.Moduli g n (fun _ => 0)) := smoothRemovedTrace A B W S R g n hs X b L Q (fun x => x*ζ x)
  have hPoint (X : G.Moduli g n (fun _ => 0)) :
      |U X| ≤ (1-ρ)⁻¹*M X ∧ |V X| ≤ (1-ρ)⁻¹*M X ∧ |U X-V X| ≤ (ρ/(1-ρ))*M X :=
    actual_moving_retained_trace_majorant G H A B W S R g n Q hg hn hQ X b L ε hL hε hεq
      (fun x => x*ξ x) (fun x => x*ζ x) hDom hGap
  obtain ⟨hU,hV⟩ := smooth_trace_measurable G H A B W S R b ξ hξ g n hg hn L hL Q hQ
  have hU' : Integrable U (wpProbability G g n) := (hM.const_mul (1-ρ)⁻¹).mono'
    hU.aestronglyMeasurable (Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using (hPoint X).1)
  have hV' : Integrable V (wpProbability G g n) := (hM.const_mul (1-ρ)⁻¹).mono'
    hV.aestronglyMeasurable (Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using (hPoint X).2.1)
  refine ⟨hU',hV',?_⟩
  have hError := norm_integral_le_of_norm_le (f := fun X => U X-V X) (hM.const_mul (ρ/(1-ρ)))
    (Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using (hPoint X).2.2)
  simpa only [Real.norm_eq_abs,integral_sub hU' hV',integral_const_mul] using hError

/-- A positive fraction of the polynomial degree survives multiplication by
the cusp scale in the logarithmic moving regime. -/
theorem moving_cutoff_degree_times_scale_lower
    (c : ℕ → ℝ) (hpos : ∀ᶠ g in atTop, 0 < c g)
    (hlog : (fun g : ℕ => log (1/c g)) =o[atTop] (fun g => log (g:ℝ)))
    (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ g : ℕ in atTop, (g:ℝ)^(σ/2)/2 ≤ c g*(huangPowerDegree σ g:ℝ) := by
  obtain ⟨eta,heta,heq⟩ := WP.V5.Spectral.ActualMovingTests.inverse_scale_power_subpower
    c hpos hlog 1 zero_lt_one 1
  filter_upwards [hpos,heq,heta.eventually (gt_mem_nhds (by linarith : (0:ℝ) < σ/2)),
    huangPowerDegree_lower σ hσ,eventually_ge_atTop (1:ℕ)] with g hPos hEq hEta hQ hg
  have hG : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hG0 : 0 < (g:ℝ) := zero_lt_one.trans_le hG
  let r := (g:ℝ)^(σ/2)
  have hr : 0 ≤ r := rpow_nonneg hG0.le _
  have hEq' : (c g)⁻¹ = (g:ℝ)^(eta g) := by simpa [zpow_neg] using hEq
  have hCoeff : 1 ≤ c g * r := by
    calc
      1 = c g * (c g)⁻¹ := (mul_inv_cancel₀ hPos.ne').symm
      _ = c g * (g:ℝ)^(eta g) := by rw [hEq']
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hG hEta.le) hPos.le
  have hr2 : r*r = (g:ℝ)^σ := by
    dsimp only [r]
    rw [← rpow_add hG0, show σ/2+σ/2=σ by ring]
  calc
    _ = 1*(r/2) := (one_mul _).symm
    _ ≤ (c g*r)*(r/2) := mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = c g*((g:ℝ)^σ/2) := by rw [← hr2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ hPos.le

/-- In the weak logarithmic moving regime of (K.1), the exact polynomial
cutoff degree beats the inverse moving scale. -/
theorem moving_cutoff_degree_times_scale_tendsto
    (c : ℕ → ℝ) (hpos : ∀ᶠ g in atTop, 0 < c g)
    (hlog : (fun g : ℕ => log (1/c g)) =o[atTop] (fun g => log (g:ℝ)))
    (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun g => c g * (huangPowerDegree σ g:ℝ)) atTop atTop := by
  have hpower : Tendsto (fun g : ℕ => ((g:ℝ)^(σ/2))/2) atTop atTop := by
    apply Tendsto.atTop_div_const (by norm_num)
    exact (tendsto_rpow_atTop (by linarith : 0 < σ/2)).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' _ (moving_cutoff_degree_times_scale_lower c hpos hlog σ hσ) hpower

/-- The exact (I6) mass loss used in (K.5) vanishes at the moving gap
`a*c²`, already under the weaker logarithmic condition on `c`. -/
theorem moving_retained_mass_loss_tendsto_zero
    (c : ℕ → ℝ) (hpos : ∀ᶠ g in atTop, 0 < c g)
    (hlog : (fun g : ℕ => log (1/c g)) =o[atTop] (fun g => log (g:ℝ)))
    (σ a L : ℝ) (hσ : 0 < σ) (ha : 0 < a) (hL : 0 < L) :
    Tendsto (fun g => exp (-(2*sqrt (a*c g^2)*L)*(huangPowerDegree σ g:ℝ))) atTop (𝓝 0) := by
  let A := 2*sqrt a*L
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr ha)) hL
  have hProd := moving_cutoff_degree_times_scale_tendsto c hpos hlog σ hσ
  have hBot : Tendsto (fun g => -A*(c g*(huangPowerDegree σ g:ℝ))) atTop atBot := by
    apply tendsto_atBot.mpr
    intro B
    filter_upwards [hProd.eventually (eventually_ge_atTop (-B/A))] with g hg
    have h := (div_le_iff₀ hA).mp hg
    linarith only [h]
  apply (tendsto_exp_atBot.comp hBot).congr'
  filter_upwards [hpos] with g hg
  simp only [Function.comp_apply, sqrt_mul ha.le, sqrt_sq hg.le, A]
  congr 1
  ring

/-- The exact moving regime version of the unweighting step in (K.5).
The bounded weighted majorant is what the preceding trace calculation supplies. -/
theorem actual_moving_unweighting_tendsto_zero
    (b : HuangBump) (L : ℝ) (hL : 1 ≤ L) (σ a : ℝ) (hσ : 0 < σ) (ha : 0 < a)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (ξ ζ : ℕ → ℝ → ℝ)
    (hTest : ∀ᶠ g in atTop, ExceptionalTest (ξ g) ∧
      (∀ ell : ℝ, 0 < ell → ell < 1/4 →
        let x := exceptionalMultiplier b ell
        |x*ξ g x| ≤ x*ζ g x) ∧
      (∀ ell : ℝ, 0 < ell → ell < 1/4 → 1/4-a*(cuspScale g (n g))^2 < ell →
        let x := exceptionalMultiplier b ell
        x*ζ g x = 0))
    (hMaj : ∀ᶠ g in atTop, Integrable
      (fun X => totalSmoothTrace A B W S R g (n g) X b L (huangPowerDegree σ g) (fun x => x*ζ g x))
        (wpProbability G g (n g)))
    (C : ℝ) (hBound : ∀ᶠ g in atTop,
      expectedSmoothTrace A B W S R g (n g) b L (huangPowerDegree σ g) (fun x => x*ζ g x) ≤ C) :
    (∀ᶠ g in atTop, Integrable (fun X => exceptionalStatistic S b X (fun x => x*ξ g x)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => expectedExceptionalStatistic G S b g (n g) (fun x => x*ξ g x)-
      expectedSmoothTrace A B W S R g (n g) b L (huangPowerDegree σ g) (fun x => x*ξ g x)) atTop (𝓝 0) := by
  let c (g : ℕ) := cuspScale g (n g)
  let Q := huangPowerDegree σ
  let ρ (g : ℕ) := exp (-(2*sqrt (a*c g^2)*L)*(Q g:ℝ))
  have hRho := moving_retained_mass_loss_tendsto_zero c hpos hlog σ a L hσ ha (zero_lt_one.trans_le hL)
  have hRho1 : ∀ᶠ g in atTop, ρ g < 1 := hRho.eventually (gt_mem_nhds zero_lt_one)
  have hRatio : Tendsto (fun g => ρ g/(1-ρ g)) atTop (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => r/(1-r)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hρ : Tendsto ρ atTop (𝓝 0) := hRho
    have h' : Tendsto ((fun r : ℝ => r/(1-r)) ∘ ρ) atTop (𝓝 0) := by
      simpa only [sub_zero,zero_div] using h.tendsto.comp hρ
    exact h'.congr fun _ => rfl
  have hCost : Tendsto (fun g => (ρ g/(1-ρ g))*C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hRatio.mul_const C
  have hSmall := (hc.pow 2).const_mul a
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hSmall
  have hBoth : ∀ᶠ g in atTop,
      Integrable (fun X => exceptionalStatistic S b X (fun x => x*ξ g x)) (wpProbability G g (n g)) ∧
      |expectedExceptionalStatistic G S b g (n g) (fun x => x*ξ g x)-
        expectedSmoothTrace A B W S R g (n g) b L (Q g) (fun x => x*ξ g x)| ≤ (ρ g/(1-ρ g))*C := by
    filter_upwards [hpos,hTest,hMaj,hBound,hRho1,hSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      eventually_ge_atTop (3:ℕ),(huangPowerDegree_tendsto σ hσ).eventually (eventually_ge_atTop 1)]
      with g hpos hTest hMaj hBound hRho hSmall hg hQ
    have hn : 1 ≤ n g := by
      by_contra! hn
      have he : n g = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
      simp [cuspScale,he] at hpos
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    rw [show (fun X => totalSmoothTrace A B W S R g (n g) X b L (Q g) (fun x => x*ζ g x)) =
      (fun X => smoothRemovedTrace A B W S R g (n g) hs X b L (Q g) (fun x => x*ζ g x)) by
        funext X
        rw [totalSmoothTrace,dite_eq_left hs]] at hMaj
    obtain ⟨hInt,_,hErr⟩ := actual_moving_expected_unweighting_from_retained_majorant G H A B W S R
      g (n g) (Q g) hg hn hQ b L (a*c g^2) hL (mul_pos ha (sq_pos_of_pos hpos)) hSmall
      (ξ g) (ζ g) hTest.1 hTest.2.1 hTest.2.2 hMaj
    refine ⟨hInt,?_⟩
    have hp : 0 ≤ ρ g/(1-ρ g) := div_nonneg (exp_nonneg _) (sub_nonneg.mpr hRho.le)
    have hErr' : |expectedExceptionalStatistic G S b g (n g) (fun x => x*ξ g x)-
        expectedSmoothTrace A B W S R g (n g) b L (Q g) (fun x => x*ξ g x)| ≤
          (ρ g/(1-ρ g))*expectedSmoothTrace A B W S R g (n g) b L (Q g) (fun x => x*ζ g x) := by
      simpa only [expectedExceptionalStatistic,expectedSmoothTrace,totalSmoothTrace,dite_eq_left hs] using hErr
    exact hErr'.trans (mul_le_mul_of_nonneg_left hBound hp)
  refine ⟨hBoth.mono (fun _ h => h.1),?_⟩
  apply squeeze_zero_norm' _ hCost
  exact hBoth.mono (fun _ h => by simpa only [norm_eq_abs] using h.2)

end WP.V5.Spectral.CriticalMeanProof
