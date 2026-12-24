import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockResidual
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianPrefixKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianShear

/-! Conditional Gaussian likelihoods for arbitrary finite collections of actual blocks. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

/-- The two full lengths, individual block scales, and original normalized full endpoint. -/
abbrev MarkedBridgeMultiblockParameters (r : ℕ) := ℝ × ℝ × (Fin r → ℝ) × (ℝ × ℝ)

/-- Parameters given by the original block lengths and actual joint terminal mark. -/
def actualMarkedBridgeMultiblockParameters {r : ℕ} (l : Fin r → ℕ) (k : ℕ)
    (z : ℤ × ℤ) : MarkedBridgeMultiblockParameters r :=
  let n := (∑ j, l j) + k
  ((n : ℝ) / (k : ℝ),
    Real.sqrt (n : ℝ) / Real.sqrt (k : ℝ),
    fun j => Real.sqrt (l j : ℝ) / Real.sqrt (k : ℝ),
    actualMarkedBridgeScaledEndpoint n z)

/-- The true residual Gaussian likelihood weighed by the full-to-terminal length ratio. -/
def actualMarkedBridgeGaussianMultiblockWeight {r : ℕ}
    (p : MarkedBridgeMultiblockParameters r) (x : BlockEndpoints r) : ℝ :=
  actualMarkedBridgeGaussianPrefixWeight (p.1, p.2.1, 1, p.2.2.2)
    (actualMarkedBridgePack (actualMarkedBridgeBlockLinearReadout p.2.2.1 x))

private theorem gaussianMultiblockWeight_formula {r : ℕ}
    (p : MarkedBridgeMultiblockParameters r) (x : BlockEndpoints r) :
    actualMarkedBridgeGaussianMultiblockWeight p x =
      p.1 * (actualMarkedBridgeGaussianDensity
        (p.2.1 • p.2.2.2 - actualMarkedBridgeBlockLinearReadout p.2.2.1 x) /
          actualMarkedBridgeGaussianDensity p.2.2.2) := by
  have h : (fun y : ℝ × ℝ => ((actualMarkedBridgePack y) 0, (actualMarkedBridgePack y) 1)) =
      id := rfl
  unfold actualMarkedBridgeGaussianMultiblockWeight actualMarkedBridgeGaussianPrefixWeight
  change _ * (actualMarkedBridgeGaussianDensity (_ - (1 : ℝ) •
    (fun y : ℝ × ℝ => ((actualMarkedBridgePack y) 0, (actualMarkedBridgePack y) 1)) _) / _) = _
  rw [h, id_eq, one_smul]

private theorem continuous_multiblockWeight {r : ℕ} :
    Continuous (Function.uncurry (actualMarkedBridgeGaussianMultiblockWeight (r := r))) := by
  unfold Function.uncurry actualMarkedBridgeGaussianMultiblockWeight
  have hPar : Continuous (fun p : MarkedBridgeMultiblockParameters r =>
      (p.1, p.2.1, (1 : ℝ), p.2.2.2)) := by fun_prop
  have hSignal : Continuous (fun p : MarkedBridgeMultiblockParameters r × BlockEndpoints r =>
      actualMarkedBridgePack (actualMarkedBridgeBlockLinearReadout p.1.2.2.1 p.2)) :=
    continuous_actualMarkedBridgePack.comp
      (continuous_actualMarkedBridgeBlockLinearReadout.comp
        (continuous_fst.snd.snd.fst.prodMk continuous_snd))
  exact continuous_actualMarkedBridgeGaussianPrefixWeight.comp
    ((hPar.comp continuous_fst).prodMk hSignal)

private noncomputable abbrev G : ℝ :=
  Classical.choose actualMarkedBridgeGaussianDensity_uniform_bound

private theorem G_spec : 0 < G ∧ ∀ d : ℝ × ℝ, |actualMarkedBridgeGaussianDensity d| ≤ G :=
  Classical.choose_spec actualMarkedBridgeGaussianDensity_uniform_bound

private theorem density_pos (d : ℝ × ℝ) : 0 < actualMarkedBridgeGaussianDensity d := by
  unfold actualMarkedBridgeGaussianDensity
  positivity [actualBCMarkedCovarianceDeterminant_pos]

private def weightBound {r : ℕ} (p : MarkedBridgeMultiblockParameters r) : ℝ :=
  |p.1| * (G / actualMarkedBridgeGaussianDensity p.2.2.2)

private theorem weightBound_nonneg {r : ℕ} (p : MarkedBridgeMultiblockParameters r) :
    0 ≤ weightBound p :=
  mul_nonneg (abs_nonneg _) (div_nonneg G_spec.1.le (density_pos _).le)

private theorem continuous_weightBound {r : ℕ} :
    Continuous (weightBound (r := r)) := by
  have hDensity : Continuous actualMarkedBridgeGaussianDensity := by
    unfold actualMarkedBridgeGaussianDensity
    fun_prop
  exact continuous_fst.abs.mul (continuous_const.div
    (hDensity.comp continuous_snd.snd.snd) (fun p => (density_pos p.2.2.2).ne'))

private theorem multiblock_weight_norm_le {r : ℕ} (p : MarkedBridgeMultiblockParameters r)
    (x : BlockEndpoints r) : ‖actualMarkedBridgeGaussianMultiblockWeight p x‖ ≤ weightBound p := by
  rw [gaussianMultiblockWeight_formula, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (density_pos p.2.2.2)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (G_spec.2 _) (density_pos _).le) (abs_nonneg _)

/-- Multiply a test of the original block endpoints by their Gaussian residual likelihood. -/
def actualMarkedBridgeGaussianMultiblockTest {r : ℕ} (p : MarkedBridgeMultiblockParameters r)
    (f : BlockEndpoints r →ᵇ ℝ) : BlockEndpoints r →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfBound
    ⟨actualMarkedBridgeGaussianMultiblockWeight p,
      continuous_multiblockWeight.comp (continuous_const.prodMk continuous_id)⟩
    (2 * weightBound p) (by
      intro x y
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans
        ((add_le_add (multiblock_weight_norm_le p x) (multiblock_weight_norm_le p y)).trans_eq
          (two_mul _).symm))) * f

/-- Exact readout of the genuine terminal Gaussian approximation from the finite block vector. -/
theorem actualMarkedBridgeGaussianMultiblockTest_apply_actual {r k : ℕ}
    (l : Fin r → ℕ) (hl : ∀ j, 0 < l j) (hk : 0 < k) (z : ℤ × ℤ)
    (f : BlockEndpoints r →ᵇ ℝ) (y : Fin (∑ j, l j) → ℕ × ℕ) :
    actualMarkedBridgeGaussianMultiblockTest (actualMarkedBridgeMultiblockParameters l k z) f
      (actualMarkedWordMultiblockEndpoints l y) =
        (((∑ j, l j) + k : ℕ) : ℝ) / (k : ℝ) *
          (actualMarkedBridgeGaussianDensity
            (actualMarkedBridgeScaledEndpoint k (z - actualMarkedWordSum y)) /
            actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint ((∑ j, l j) + k) z))
          * f (actualMarkedWordMultiblockEndpoints l y) := by
  change actualMarkedBridgeGaussianMultiblockWeight
    (actualMarkedBridgeMultiblockParameters l k z) (actualMarkedWordMultiblockEndpoints l y) * _ = _
  rw [gaussianMultiblockWeight_formula]
  unfold actualMarkedBridgeMultiblockParameters
  rw [← actualMarkedBridgeScaledEndpoint_multiblock_residual l hl hk]

/-- The parameterized Gaussian block test converges uniformly on compact block endpoint sets. -/
theorem actualMarkedBridgeGaussianMultiblockTest_tendstoUniformlyOn {r : ℕ}
    {p : ℕ → MarkedBridgeMultiblockParameters r} {p₀ : MarkedBridgeMultiblockParameters r}
    (hp : Tendsto p atTop (𝓝 p₀)) (f : BlockEndpoints r →ᵇ ℝ)
    (K : Set (BlockEndpoints r)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => actualMarkedBridgeGaussianMultiblockTest (p n) f x)
      (actualMarkedBridgeGaussianMultiblockTest p₀ f) atTop K := by
  let F (v : MarkedBridgeMultiblockParameters r) :=
    (actualMarkedBridgeGaussianMultiblockTest v f).toContinuousMap
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : MarkedBridgeMultiblockParameters r × BlockEndpoints r =>
      actualMarkedBridgeGaussianMultiblockWeight q.1 q.2 * f q.2)
    exact continuous_multiblockWeight.mul (f.continuous.comp continuous_snd)
  exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hF.continuousAt.tendsto.comp hp)) K hK

/-- The varying Gaussian block tests have a common eventual bound along converging parameters. -/
theorem actualMarkedBridgeGaussianMultiblockTest_eventually_bounded {r : ℕ}
    {p : ℕ → MarkedBridgeMultiblockParameters r} {p₀ : MarkedBridgeMultiblockParameters r}
    (hp : Tendsto p atTop (𝓝 p₀)) (f : BlockEndpoints r →ᵇ ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x : BlockEndpoints r,
      ‖actualMarkedBridgeGaussianMultiblockTest (p n) f x -
        actualMarkedBridgeGaussianMultiblockTest p₀ f x‖ ≤ C := by
  have hAny (q : MarkedBridgeMultiblockParameters r) (x : BlockEndpoints r) :
      ‖actualMarkedBridgeGaussianMultiblockTest q f x‖ ≤ weightBound q * ‖f‖ := by
    change ‖actualMarkedBridgeGaussianMultiblockWeight q x * f x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (multiblock_weight_norm_le q x) (f.norm_coe_le_norm x) (norm_nonneg _)
      (weightBound_nonneg q)
  have hLim := continuous_weightBound.continuousAt.tendsto.comp hp
  refine ⟨(2 * weightBound p₀ + 1) * ‖f‖ + 1, by positivity [weightBound_nonneg p₀], ?_⟩
  filter_upwards [hLim.eventually (gt_mem_nhds (lt_add_one (weightBound p₀)))] with n hn
  intro x
  change weightBound (p n) < weightBound p₀ + 1 at hn
  calc
    _ ≤ ‖actualMarkedBridgeGaussianMultiblockTest (p n) f x‖ +
        ‖actualMarkedBridgeGaussianMultiblockTest p₀ f x‖ := norm_sub_le _ _
    _ ≤ (weightBound p₀ + 1) * ‖f‖ + weightBound p₀ * ‖f‖ :=
      add_le_add ((hAny _ _).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))) (hAny _ _)
    _ ≤ _ := by nlinarith

end WP.V5.Brownian.BC.OrdinaryOffspring
