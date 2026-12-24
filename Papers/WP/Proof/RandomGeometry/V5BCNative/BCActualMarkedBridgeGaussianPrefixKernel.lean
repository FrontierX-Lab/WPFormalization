import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeLikelihoodLimit
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! The centered Gaussian likelihood in coordinates of the original prefix. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)

/-- Parameters of a normalized two-block likelihood and its actual full endpoint. -/
abbrev MarkedBridgePrefixParameters := ℝ × ℝ × ℝ × (ℝ × ℝ)

/-- The bivariate Gaussian likelihood of a centered prefix under a specified full endpoint.
The first entry is the length ratio, and the next two scale the full and prefix displacements. -/
def actualMarkedBridgeGaussianPrefixWeight (a : MarkedBridgePrefixParameters) (x : Endpoint) : ℝ :=
  a.1 * (actualMarkedBridgeGaussianDensity
      (a.2.1 • a.2.2.2 - a.2.2.1 • (x 0, x 1)) /
    actualMarkedBridgeGaussianDensity a.2.2.2)

private theorem density_pos (d : ℝ × ℝ) : 0 < actualMarkedBridgeGaussianDensity d := by
  unfold actualMarkedBridgeGaussianDensity
  positivity [actualBCMarkedCovarianceDeterminant_pos]

private theorem continuous_density : Continuous actualMarkedBridgeGaussianDensity := by
  unfold actualMarkedBridgeGaussianDensity
  fun_prop

theorem continuous_actualMarkedBridgeGaussianPrefixWeight :
    Continuous (Function.uncurry actualMarkedBridgeGaussianPrefixWeight) := by
  unfold Function.uncurry actualMarkedBridgeGaussianPrefixWeight
  refine continuous_fst.fst.mul ((continuous_density.comp (?_ : Continuous _)).div
    (continuous_density.comp continuous_fst.snd.snd.snd) (fun p => (density_pos p.1.2.2.2).ne'))
  exact (continuous_fst.snd.fst.smul continuous_fst.snd.snd.snd).sub
    (continuous_fst.snd.snd.fst.smul
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_snd)))

private theorem prefixWeight_abs_le (a : MarkedBridgePrefixParameters) (x : Endpoint)
    {G : ℝ} (hG : ∀ v : ℝ × ℝ, |actualMarkedBridgeGaussianDensity v| ≤ G) :
    |actualMarkedBridgeGaussianPrefixWeight a x| ≤
      |a.1| * (G / actualMarkedBridgeGaussianDensity a.2.2.2) := by
  unfold actualMarkedBridgeGaussianPrefixWeight
  rw [abs_mul, abs_div, abs_of_pos (density_pos a.2.2.2)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hG _) (density_pos _).le) (abs_nonneg _)

/-- The Gaussian prefix test is bounded and continuous, for every fixed endpoint and split. -/
def actualMarkedBridgeGaussianPrefixTest (a : MarkedBridgePrefixParameters)
    (f : Endpoint →ᵇ ℝ) : Endpoint →ᵇ ℝ :=
  let G := Classical.choose actualMarkedBridgeGaussianDensity_uniform_bound
  have hGlobal : ∀ d : ℝ × ℝ, |actualMarkedBridgeGaussianDensity d| ≤ G :=
    (Classical.choose_spec actualMarkedBridgeGaussianDensity_uniform_bound).2
  let B := |a.1| * (G / actualMarkedBridgeGaussianDensity a.2.2.2)
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => actualMarkedBridgeGaussianPrefixWeight a x * f x,
      (continuous_actualMarkedBridgeGaussianPrefixWeight.comp
        (continuous_const.prodMk continuous_id)).mul f.continuous⟩
    (2 * B * ‖f‖) (by
      intro x y
      have hBound (v : Endpoint) :
          ‖actualMarkedBridgeGaussianPrefixWeight a v * f v‖ ≤ B * ‖f‖ := by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (prefixWeight_abs_le a v hGlobal) (f.norm_coe_le_norm v) (norm_nonneg _)
          ((abs_nonneg _).trans (prefixWeight_abs_le a v hGlobal))
      change dist (actualMarkedBridgeGaussianPrefixWeight a x * f x)
        (actualMarkedBridgeGaussianPrefixWeight a y * f y) ≤ 2 * B * ‖f‖
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hBound x) (hBound y)).trans_eq (by ring)))

/-- Gaussian likelihood tests vary uniformly on compact sets as the full endpoint and split vary. -/
theorem actualMarkedBridgeGaussianPrefixTest_tendstoUniformlyOn
    {a : ℕ → MarkedBridgePrefixParameters} {a₀ : MarkedBridgePrefixParameters}
    (ha : Tendsto a atTop (𝓝 a₀)) (f : Endpoint →ᵇ ℝ)
    (K : Set Endpoint) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => actualMarkedBridgeGaussianPrefixTest (a n) f x)
      (actualMarkedBridgeGaussianPrefixTest a₀ f) atTop K := by
  let F (p : MarkedBridgePrefixParameters) : C(Endpoint, ℝ) :=
    (actualMarkedBridgeGaussianPrefixTest p f).toContinuousMap
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : MarkedBridgePrefixParameters × Endpoint =>
      actualMarkedBridgeGaussianPrefixWeight p.1 p.2 * f p.2)
    exact continuous_actualMarkedBridgeGaussianPrefixWeight.mul (f.continuous.comp continuous_snd)
  exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hF.continuousAt.tendsto.comp ha)) K hK

/-- Along a converging sequence of physical split data, the Gaussian likelihood tests
are eventually bounded by one constant on the whole prefix endpoint space. -/
theorem actualMarkedBridgeGaussianPrefixTest_eventually_bounded
    {a : ℕ → MarkedBridgePrefixParameters} {a₀ : MarkedBridgePrefixParameters}
    (ha : Tendsto a atTop (𝓝 a₀)) (f : Endpoint →ᵇ ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x : Endpoint,
      ‖actualMarkedBridgeGaussianPrefixTest (a n) f x -
          actualMarkedBridgeGaussianPrefixTest a₀ f x‖ ≤ C := by
  obtain ⟨G, hGpos, hG⟩ := actualMarkedBridgeGaussianDensity_uniform_bound
  let b (p : MarkedBridgePrefixParameters) :=
    |p.1| * (G / actualMarkedBridgeGaussianDensity p.2.2.2)
  have hb : Continuous b := by
    exact continuous_fst.abs.mul (continuous_const.div
      (continuous_density.comp continuous_snd.snd.snd) (fun p => (density_pos p.2.2.2).ne'))
  have hB (p : MarkedBridgePrefixParameters) : 0 ≤ b p :=
    mul_nonneg (abs_nonneg _) (div_nonneg hGpos.le (density_pos _).le)
  have hAny (p : MarkedBridgePrefixParameters) (x : Endpoint) :
      ‖actualMarkedBridgeGaussianPrefixTest p f x‖ ≤ b p * ‖f‖ := by
    change ‖actualMarkedBridgeGaussianPrefixWeight p x * f x‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (prefixWeight_abs_le p x hG) (f.norm_coe_le_norm x)
      (norm_nonneg _) (hB p)
  have hBlim := hb.continuousAt.tendsto.comp ha
  refine ⟨(2 * b a₀ + 1) * ‖f‖ + 1, by positivity [hB a₀], ?_⟩
  filter_upwards [hBlim.eventually (gt_mem_nhds (lt_add_one (b a₀)))] with n hn
  intro x
  change b (a n) < b a₀ + 1 at hn
  calc
    _ ≤ ‖actualMarkedBridgeGaussianPrefixTest (a n) f x‖ +
        ‖actualMarkedBridgeGaussianPrefixTest a₀ f x‖ := norm_sub_le _ _
    _ ≤ (b a₀ + 1) * ‖f‖ + b a₀ * ‖f‖ :=
      add_le_add ((hAny _ _).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))) (hAny _ _)
    _ ≤ _ := by nlinarith

end WP.V5.Brownian.BC.OrdinaryOffspring
