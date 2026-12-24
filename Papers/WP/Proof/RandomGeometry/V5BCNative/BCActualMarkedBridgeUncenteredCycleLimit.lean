import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeCyclePushforward
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! The exact terminal slope vanishes for the original uncentered first-passage interpolation. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev Word (n : ℕ) := Fin n → ℕ × ℕ

private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩
private def unitTime : ArityPath := ⟨Subtype.val, continuous_subtype_val⟩
private def drift (n : ℕ) : ℝ := -(Real.sqrt (n : ℝ))⁻¹
private def probDirac (a : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac a, inferInstance⟩
private def restore (p : ArityPath × ℝ) : ArityPath := p.1 + p.2 • unitTime

private theorem continuous_restore : Continuous restore :=
  continuous_fst.add (continuous_snd.smul continuous_const)

private theorem continuous_probDirac : Continuous probDirac := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ]
  intro f
  change Tendsto (fun y : ℝ => ∫ x, f x ∂Measure.dirac y) (𝓝 a)
    (𝓝 (∫ x, f x ∂Measure.dirac a))
  have hf : Tendsto (fun y : ℝ => f y) (𝓝 a) (𝓝 (f a)) := f.continuous.continuousAt
  simpa only [integral_dirac] using hf

private theorem restore_centered (x : ArityPath) (h0 : x actualMarkedArityTimeZero = 0) :
    restore (actualArityBridgeEndpointCentered x, x t₁) = x := by
  ext t
  change x t - ((1 - (t : ℝ)) * x actualMarkedArityTimeZero + (t : ℝ) * x t₁) +
    x t₁ * (t : ℝ) = x t
  rw [h0]
  ring

private theorem actual_terminal {n : ℕ} (hn : 0 < n) (x : Word n)
    (h : (actualMarkedWordSum x).1 = -1) : actualMarkedWordArityPath x t₁ = drift n := by
  have ht : t₁ = actualMarkedBridgeArityGridTime (n := n) (m := n) le_rfl := by
    apply Subtype.ext
    change 1 = (n : ℝ) / n
    exact (div_self (Nat.cast_ne_zero.2 hn.ne')).symm
  have hs : actualMarkedBridgeIntegerArityPartialSum x n = -1 := by
    unfold actualMarkedBridgeIntegerArityPartialSum
    simp only [Fin.isLt, ite_true]
    simpa only [actualMarkedWordSum, Prod.fst_sum] using h
  rw [ht, actualMarkedWordArityPath_grid hn le_rfl, actualMarkedBridgeArityGridHeight,
    ← actualMarkedBridgeIntegerArityPartialSum_cast, hs]
  simp [drift]

private def rotatedLaw (p : ProbabilityMeasure ArityPath) (n : ℕ) (z : ℤ × ℤ) :=
  (actualMarkedBridgeCycleRootedProbability p n z).map
    (Function.uncurry actualArityBridgeCircularRotation)

/-- Restore the exact terminal slope to obtain the uncentered good-word law. -/
def actualMarkedBridgeCycleArityProbability (p : ProbabilityMeasure ArityPath)
    (n : ℕ) (z : ℤ × ℤ) : ProbabilityMeasure ArityPath :=
  ((rotatedLaw p n z).prod (probDirac (drift n))).map restore

private theorem conditioned_ae_endpoint (n : ℕ) (z : ℤ × ℤ) :
    ∀ᵐ x ∂actualMarkedBridgeConditioned n z, actualMarkedWordSum x = z := by
  have hE : MeasurableSet {x : Word n | actualMarkedWordSum x = z} :=
    (to_countable _).measurableSet
  have hR : ∀ᵐ x ∂(actualMarkedWordProbability n).restrict {x | actualMarkedWordSum x = z},
      actualMarkedWordSum x = z := ae_restrict_mem hE
  exact hR.filter_mono (Measure.ae_le_iff_absolutelyContinuous.2 Measure.smul_absolutelyContinuous)

/-- At admissible original endpoints the uncentered law is the push-forward of the actual
marked conditional product by the actual good-word interpolation. -/
theorem actualMarkedBridgeCycleArityProbability_toMeasure (p : ProbabilityMeasure ArityPath)
    {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) (hPos : 0 < actualMarkedBridgePointMass n z)
    (hEnd : z.1 = -1) :
    (actualMarkedBridgeCycleArityProbability p n z : Measure ArityPath) =
      (actualMarkedBridgeConditioned n z).map (fun x =>
        actualMarkedWordArityPath (actualMarkedBridgeSelectGoodWord hn x)) := by
  let R := Function.uncurry actualArityBridgeCircularRotation
  let q := drift n
  let T := fun x : ArityPath => (x, q)
  let L := actualMarkedBridgeCycleRootedPath hn
  let μ := actualMarkedBridgeConditioned n z
  have hR : Measurable R := continuous_actualArityBridgeCircularRotation.measurable
  have hT : Measurable T := measurable_id.prodMk measurable_const
  have hL : Measurable L := measurable_of_countable _
  have hν : (actualMarkedBridgeCycleRootedProbability p n z : Measure _) = μ.map L := by
    simp [actualMarkedBridgeCycleRootedProbability, hn, hPos, μ, L]
    rfl
  change Measure.map restore
    ((Measure.map R (actualMarkedBridgeCycleRootedProbability p n z : Measure _)).prod
      (Measure.dirac q)) = _
  rw [hν, Measure.prod_dirac, Measure.map_map continuous_restore.measurable hT,
    Measure.map_map (continuous_restore.measurable.comp hT) hR,
    Measure.map_map ((continuous_restore.measurable.comp hT).comp hR) hL]
  apply Measure.map_congr
  filter_upwards [conditioned_ae_endpoint n z] with x hx
  have he : (actualMarkedWordSum x).1 = -1 := (congrArg Prod.fst hx).trans hEnd
  let Y := actualMarkedWordArityPath (actualMarkedBridgeSelectGoodWord hn x)
  have hSum : (actualMarkedWordSum (actualMarkedBridgeSelectGoodWord hn x)).1 = -1 :=
    Eq.trans (congrArg Prod.fst
      (actualMarkedBridgeRotateWord_sum (actualMarkedBridgeGoodRotation hn x) x)) he
  have hEndY : Y t₁ = q := actual_terminal hn _ hSum
  change restore (R (L x), q) = Y
  have hc : R (L x) = actualArityBridgeEndpointCentered Y :=
    (actualMarkedBridgeGoodWordCenteredPath_eq_rotation hn x he).symm
  rw [hc, ← hEndY]
  exact restore_centered Y (actualMarkedWordArityPath_zero _)

/-- The original uncentered scalar arity interpolation of good cyclic words converges to the
actual minimum-shifted Wiener bridge under the exact joint endpoint conditioning. -/
theorem actualMarkedBridgeCycleArityProbability_weak_limit
    (p : ProbabilityMeasure ArityPath) (z : ℕ → ℤ × ℤ) (d : ℝ)
    (hEnd : ∀ᶠ n in atTop, (z n).1 = -1)
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 (0, d))) :
    Tendsto (fun n => actualMarkedBridgeCycleArityProbability p n (z n)) atTop
      (𝓝 (((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum).map
        (Function.uncurry actualArityBridgeCircularRotation))) := by
  let ν := ((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum).map
    (Function.uncurry actualArityBridgeCircularRotation)
  have hR : Tendsto (fun n => rotatedLaw p n (z n)) atTop (𝓝 ν) :=
    actualMarkedBridgeCycleRootedProbability_rotated_limit p z d hEnd hz
  have hDrift : Tendsto drift atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => -(Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0)
    simpa only [neg_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg
  have hD := continuous_probDirac.continuousAt.tendsto.comp hDrift
  have hProd : Tendsto (fun n => (rotatedLaw p n (z n)).prod (probDirac (drift n))) atTop
      (𝓝 (ν.prod (probDirac 0))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hR.prodMk_nhds hD)
  have hLaw : (ν.prod (probDirac 0)).map restore = ν := by
    apply Subtype.ext
    change Measure.map restore ((ν : Measure ArityPath).prod (Measure.dirac 0)) = _
    let g (x : ArityPath) : ArityPath × ℝ := (x, 0)
    have hg : Measurable g := measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac]
    change Measure.map restore ((ν : Measure ArityPath).map g) = (ν : Measure ArityPath)
    rw [Measure.map_map continuous_restore.measurable hg]
    have he : restore ∘ g = id := by funext x; simp [restore, g]
    rw [he, Measure.map_id]
  simpa only [actualMarkedBridgeCycleArityProbability, hLaw] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd continuous_restore

end WP.V5.Brownian.BC.OrdinaryOffspring
