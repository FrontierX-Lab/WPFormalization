import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.SourceLimit
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.FinitePrefix
import Mathlib.Analysis.Distribution.TestFunction

/-! Positive linear functional produced by the ACTUAL normalized smooth
spectral statistics. No positivity or limiting functional is supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityLimit
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof
open MeasureTheory Set Filter Real TopologicalSpace
open scoped _root_.Topology Distributions

abbrev MultiplierTest := TestFunction (⟨Ioi (1 : ℝ),isOpen_Ioi⟩ : Opens ℝ) ℝ ⊤

lemma multiplier_test_exceptional (phi : MultiplierTest) : ExceptionalTest phi :=
  ⟨phi.contDiff,phi.hasCompactSupport,phi.tsupport_subset⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)

include RH in
lemma actual_exceptional_terms_summable (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi) :
    Summable (exceptionalTerm S b X psi) := by
  obtain ⟨eps,_F,_heps,heps4,_hF,_hb,hw⟩ := MultiplierWindow.multiplier_test_window_proved b
    (testQuotient psi) (testQuotient_exceptional psi hpsi)
  apply exceptional_terms_summable S RH b X psi (1/4-eps) (by linarith)
  intro ell hp hq he
  have h := (hw ell hp hq).2 he
  have hc := congrFun (testQuotient_cancel psi hpsi) (exceptionalMultiplier b ell)
  exact hc.symm.trans h

include RH in
lemma actual_exceptional_statistic_add (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (phi chi : MultiplierTest) :
    exceptionalStatistic S b X (phi+chi)=exceptionalStatistic S b X phi+exceptionalStatistic S b X chi := by
  have ht : exceptionalTerm S b X (phi+chi)=fun j => exceptionalTerm S b X phi j+exceptionalTerm S b X chi j := by
    funext j
    unfold exceptionalTerm
    cases S.positiveEigenvalue X j with
    | none => simp
    | some ell =>
        change (if 0<ell ∧ ell<1/4 then (phi+chi : ℝ → ℝ) (exceptionalMultiplier b ell) else 0)=
          (if 0<ell ∧ ell<1/4 then phi (exceptionalMultiplier b ell) else 0)+
          (if 0<ell ∧ ell<1/4 then chi (exceptionalMultiplier b ell) else 0)
        split_ifs
        · rfl
        · exact (zero_add (0 : ℝ)).symm
  rw [exceptionalStatistic,ht]
  exact Summable.tsum_add (actual_exceptional_terms_summable S RH b X phi (multiplier_test_exceptional phi))
    (actual_exceptional_terms_summable S RH b X chi (multiplier_test_exceptional chi))

lemma actual_exceptional_statistic_smul (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (r : ℝ) (phi : MultiplierTest) :
    exceptionalStatistic S b X (r • phi)=r*exceptionalStatistic S b X phi := by
  have ht : exceptionalTerm S b X (r • phi)=fun j => r*exceptionalTerm S b X phi j := by
    funext j
    unfold exceptionalTerm
    cases S.positiveEigenvalue X j with
    | none => simp
    | some ell =>
        change (if 0<ell ∧ ell<1/4 then (r • (phi : ℝ → ℝ)) (exceptionalMultiplier b ell) else 0)=
          r*(if 0<ell ∧ ell<1/4 then phi (exceptionalMultiplier b ell) else 0)
        split_ifs <;> simp only [Pi.smul_apply,smul_eq_mul,mul_zero]
  rw [exceptionalStatistic,ht]
  exact tsum_mul_left

/-- The value is the limit of ORIGINAL actual normalized expectations.
It is defined before, and independently of, the orbital reduction premise. -/
def multiplierValue (b : HuangBump) (gs ns : ℕ → ℕ) (phi : MultiplierTest) : ℝ :=
  limUnder atTop (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
    exceptionalStatistic S b X phi/(gs i : ℝ) ∂wpProbability G (gs i) (ns i))

variable (G) (H) (A)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
include G H A B W S RH D

lemma actual_expectation_tendsto_multiplier_value
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) (phi : MultiplierTest) :
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      exceptionalStatistic S b X phi/(gs i : ℝ) ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 (multiplierValue S b gs ns phi)) ∧
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      exceptionalStatistic S b X phi/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |exceptionalStatistic S b X phi/(gs i : ℝ)-multiplierValue S b gs ns phi|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨m,hi,hm⟩ := source_actual_smooth_spectral_L1_exists G H A B W S RH D
    gs ns hg lam hlam hdensity hOrb b phi (multiplier_test_exceptional phi)
  have hp := eventual_actual_wp_probability G gs ns hg lam hlam hdensity
  have he := expectation_tendsto_of_L1 (fun i => wpProbability G (gs i) (ns i)) _ hp hi m hm
  have hv : multiplierValue S b gs ns phi=m := he.limUnder_eq
  rw [hv]
  exact ⟨he,hi,hm⟩

lemma multiplier_value_add
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) (phi chi : MultiplierTest) :
    multiplierValue S b gs ns (phi+chi)=multiplierValue S b gs ns phi+multiplierValue S b gs ns chi := by
  have hp := actual_expectation_tendsto_multiplier_value G H A S RH B W D gs ns hg lam hlam hdensity hOrb b phi
  have hc := actual_expectation_tendsto_multiplier_value G H A S RH B W D gs ns hg lam hlam hdensity hOrb b chi
  have ha := actual_expectation_tendsto_multiplier_value G H A S RH B W D gs ns hg lam hlam hdensity hOrb b (phi+chi)
  apply tendsto_nhds_unique ha.1
  apply (hp.1.add hc.1).congr'
  filter_upwards [hp.2.1,hc.2.1] with i hpi hci
  rw [←integral_add hpi hci]
  apply integral_congr_ae
  apply ae_of_all
  intro X
  simpa only [FunLike.coe_add,Pi.add_apply,add_div] using
    (congrArg (fun z : ℝ => z/(gs i : ℝ)) (actual_exceptional_statistic_add S RH b X phi chi)).symm

lemma multiplier_value_smul
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) (r : ℝ) (phi : MultiplierTest) :
    multiplierValue S b gs ns (r • phi)=r*multiplierValue S b gs ns phi := by
  have hp := actual_expectation_tendsto_multiplier_value G H A S RH B W D gs ns hg lam hlam hdensity hOrb b phi
  have ha := actual_expectation_tendsto_multiplier_value G H A S RH B W D gs ns hg lam hlam hdensity hOrb b (r • phi)
  apply tendsto_nhds_unique ha.1
  apply (hp.1.const_mul r).congr'
  filter_upwards [] with i
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro X
  simpa only [FunLike.coe_smul,mul_div_assoc] using
    (congrArg (fun z : ℝ => z/(gs i : ℝ)) (actual_exceptional_statistic_smul S b X r phi)).symm

/-- Genuine positive linear limit functional on Cc-infinity((1,infinity)).
The upstream premise is the actual orbital L1 theorem, never a positive
functional or a desired spectral/Radon limit field. -/
theorem source_multiplier_linear_exists
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) :
    ∃ L : MultiplierTest →ₗ[ℝ] ℝ, ∀ phi : MultiplierTest,L phi=multiplierValue S b gs ns phi := by
  refine ⟨{ toFun := multiplierValue S b gs ns
            map_add' := multiplier_value_add G H A S RH B W D gs ns hg lam hlam hdensity hOrb b
            map_smul' := ?_ },fun _ => rfl⟩
  intro r phi
  exact multiplier_value_smul G H A S RH B W D gs ns hg lam hlam hdensity hOrb b r phi

lemma multiplier_value_nonneg
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump)
    (phi : MultiplierTest) (hphi : ∀ x : ℝ,0≤phi x) :
    0 ≤ multiplierValue S b gs ns phi := by
  have hp := actual_expectation_tendsto_multiplier_value G H A S RH B W D gs ns hg lam hlam hdensity hOrb b phi
  apply ge_of_tendsto hp.1
  apply Eventually.of_forall
  intro i
  apply integral_nonneg
  intro X
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact tsum_nonneg (fun j => ActualPrefix.exceptionalTerm_nonneg S b X phi hphi j)

end WP.V5.Spectral.PositiveDensityLimit
