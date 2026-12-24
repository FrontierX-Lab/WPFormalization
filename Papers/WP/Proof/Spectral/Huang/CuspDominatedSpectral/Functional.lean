import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.SourceLimit
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.LocalBound

/-! A positive linear functional produced from the original n-normalized
spectral statistics. The only explicit unresolved OWN reduction is the
finite-Q estimate; no limiting functional or positive measure is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.Spectral.CuspDominated
open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit
open MeasureTheory Set Filter Real

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- The actual normalized expectation limit, defined independently of any
orbital or finite-Q hypothesis. -/
def cuspMultiplierValue (S : SpectralGeometry H) (b : HuangBump) (gs ns : ℕ → ℕ)
    (phi : MultiplierTest) : ℝ :=
  limUnder atTop (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
    exceptionalStatistic S b X phi / (ns i : ℝ) ∂wpProbability G (gs i) (ns i))

variable (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC

/-- Conditional finite-Q reduction, with the actual full orbital supplier
proved internally and the exact critical Ω constants used. -/
theorem actual_smooth_spectral_L1_from_finite_Q (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi)
    (hFinite : FiniteQReduction A S b psi) :
    ∃ m : ℝ,
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        exceptionalStatistic S b X psi / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |exceptionalStatistic S b X psi / (ns i : ℝ) - m| ∂wpProbability G (gs i) (ns i))
        atTop (𝓝 0) := by
  obtain ⟨_d,_hc,m,_hm,hi,hlim⟩ := actual_smooth_spectral_Cauchy_from_finite_Q A B W D
    Top MI AC S gs ns hg hd b psi hpsi hFinite
  exact ⟨m,hi,hlim⟩

lemma actual_expectation_tendsto_cusp_value (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) (phi : MultiplierTest)
    (hFinite : FiniteQReduction A S b phi) :
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      exceptionalStatistic S b X phi / (ns i : ℝ) ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 (cuspMultiplierValue S b gs ns phi)) ∧
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      exceptionalStatistic S b X phi / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |exceptionalStatistic S b X phi / (ns i : ℝ) - cuspMultiplierValue S b gs ns phi|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨m,hi,hm⟩ := actual_smooth_spectral_L1_from_finite_Q A B W D Top MI AC S gs ns hg hd
    b phi (multiplier_test_exceptional phi) hFinite
  have hp := WP.V5.DenseSimple.actual_wp_probability_eventually (G:=G) gs ns hg
    (WP.V5.DenseSimple.cusps_tendsto gs ns hg hd)
  have he := expectation_tendsto_of_L1 (fun i => wpProbability G (gs i) (ns i)) _ hp hi m hm
  have hv : cuspMultiplierValue S b gs ns phi = m := he.limUnder_eq
  rw [hv]
  exact ⟨he,hi,hm⟩

lemma cusp_value_nonnegative (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) (phi : MultiplierTest) (hphi : ∀ x : ℝ, 0 ≤ phi x)
    (hFinite : FiniteQReduction A S b phi) :
    0 ≤ cuspMultiplierValue S b gs ns phi := by
  have hp := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b phi hFinite
  apply ge_of_tendsto hp.1
  exact Eventually.of_forall (fun i => integral_nonneg (fun X =>
    div_nonneg (tsum_nonneg (fun j => ActualPrefix.exceptionalTerm_nonneg S b X phi hphi j))
      (Nat.cast_nonneg _)))

include RH in
lemma cusp_value_add (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) (phi chi : MultiplierTest)
    (hFinite : ∀ psi : ℝ → ℝ, ExceptionalTest psi → FiniteQReduction A S b psi) :
    cuspMultiplierValue S b gs ns (phi+chi) =
      cuspMultiplierValue S b gs ns phi+cuspMultiplierValue S b gs ns chi := by
  have hp := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b phi
    (hFinite phi (multiplier_test_exceptional phi))
  have hc := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b chi
    (hFinite chi (multiplier_test_exceptional chi))
  have ha := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b (phi+chi)
    (hFinite (phi+chi) (multiplier_test_exceptional (phi+chi)))
  apply tendsto_nhds_unique ha.1
  apply (hp.1.add hc.1).congr'
  filter_upwards [hp.2.1,hc.2.1] with i hpi hci
  rw [←integral_add hpi hci]
  apply integral_congr_ae
  exact Eventually.of_forall (fun X => by
    simpa only [FunLike.coe_add,Pi.add_apply,add_div] using
      (congrArg (fun z : ℝ => z / (ns i : ℝ))
        (actual_exceptional_statistic_add S RH b X phi chi)).symm)

lemma cusp_value_smul (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) (r : ℝ) (phi : MultiplierTest)
    (hFinite : ∀ psi : ℝ → ℝ, ExceptionalTest psi → FiniteQReduction A S b psi) :
    cuspMultiplierValue S b gs ns (r • phi) = r*cuspMultiplierValue S b gs ns phi := by
  have hp := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b phi
    (hFinite phi (multiplier_test_exceptional phi))
  have ha := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b (r • phi)
    (hFinite (r • phi) (multiplier_test_exceptional (r • phi)))
  apply tendsto_nhds_unique ha.1
  apply (hp.1.const_mul r).congr
  intro i
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun X => by
    simpa only [FunLike.coe_smul,mul_div_assoc] using
      (congrArg (fun z : ℝ => z / (ns i : ℝ))
        (actual_exceptional_statistic_smul S b X r phi)).symm)

include RH in
theorem source_cusp_positive_linear_functional (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump)
    (hFinite : ∀ psi : ℝ → ℝ, ExceptionalTest psi → FiniteQReduction A S b psi) :
    ∃ L : MultiplierTest →ₗ[ℝ] ℝ,
      (∀ phi : MultiplierTest, L phi = cuspMultiplierValue S b gs ns phi) ∧
      (∀ phi : MultiplierTest, (∀ x : ℝ, 0 ≤ phi x) → 0 ≤ L phi) := by
  let L : MultiplierTest →ₗ[ℝ] ℝ :=
    { toFun := cuspMultiplierValue S b gs ns
      map_add' := fun phi chi =>
        cusp_value_add A B W D Top MI AC S RH gs ns hg hd b phi chi hFinite
      map_smul' := fun r phi => cusp_value_smul A B W D Top MI AC S gs ns hg hd b r phi hFinite }
  refine ⟨L,fun _ => rfl,?_⟩
  intro phi hphi
  exact cusp_value_nonnegative A B W D Top MI AC S gs ns hg hd b phi hphi
    (hFinite phi (multiplier_test_exceptional phi))

end WP.V5.Spectral.CuspDominated
