import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockLaw

/-! Joint Gaussian limits of actual independent consecutive marked blocks. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

/-- The exact probability law of the vector of actual block endpoints. -/
def actualMarkedBridgeMultiblockEndpointLaw {r : ℕ} (lengths : Fin r → ℕ) :
    ProbabilityMeasure (BlockEndpoints r) :=
  letI : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  ⟨(actualMarkedWordProbability (∑ j, lengths j)).map (actualMarkedWordMultiblockEndpoints lengths),
    inferInstance⟩

/-- Independent copies of the true bivariate Gaussian law on the finite vector of blocks. -/
def actualMarkedBridgeMultiblockGaussianLaw (r : ℕ) : ProbabilityMeasure (BlockEndpoints r) :=
  letI : ∀ _ : Fin r, IsProbabilityMeasure (actualMarkedBridgeGaussianLaw : Measure Endpoint) :=
    fun _ => (actualMarkedBridgeGaussianLaw).prop
  ⟨(Measure.pi fun _ : Fin r => (actualMarkedBridgeGaussianLaw : Measure Endpoint)).map
    (WithLp.toLp 2), inferInstance⟩

/-- Every finite vector of growing actual blocks converges jointly to its independent Gaussians. -/
theorem actualMarkedBridgeMultiblockEndpointLaw_tendsto {r : ℕ} (lengths : ℕ → Fin r → ℕ)
    (hLength : ∀ j, Tendsto (fun n => lengths n j) atTop atTop) :
    Tendsto (fun n => actualMarkedBridgeMultiblockEndpointLaw (lengths n)) atTop
      (𝓝 (actualMarkedBridgeMultiblockGaussianLaw r)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let μ (n : ℕ) (j : Fin r) : Measure Endpoint := actualMarkedBridgeEndpointLaw (lengths n j)
  let ν (_ : Fin r) : Measure Endpoint := actualMarkedBridgeGaussianLaw
  let : ∀ n j, IsProbabilityMeasure (μ n j) :=
    fun n j => (actualMarkedBridgeEndpointLaw (lengths n j)).prop
  let : ∀ j, IsProbabilityMeasure (ν j) := fun _ => actualMarkedBridgeGaussianLaw.prop
  have hFinite (n : ℕ) :
      charFun (actualMarkedBridgeMultiblockEndpointLaw (lengths n) : Measure _) t =
        ∏ j, charFun (μ n j) (t j) := by
    change charFun ((actualMarkedWordProbability (∑ j, lengths n j)).map
      (actualMarkedWordMultiblockEndpoints (lengths n))) t = _
    rw [actualMarkedWordMultiblockEndpoints_map]
    exact charFun_pi t
  have hLimit : charFun (actualMarkedBridgeMultiblockGaussianLaw r : Measure _) t =
      ∏ j, charFun (ν j) (t j) := charFun_pi t
  have hJ (j : Fin r) : Tendsto (fun n => charFun (μ n j) (t j)) atTop
      (𝓝 (charFun (ν j) (t j))) :=
    ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
      actualMarkedBridgeEndpointLaw_tendsto) (t j)).comp (hLength j)
  simpa only [hFinite, hLimit] using
    (tendsto_finsetProd Finset.univ (fun j _ => hJ j))

end WP.V5.Brownian.BC.OrdinaryOffspring
