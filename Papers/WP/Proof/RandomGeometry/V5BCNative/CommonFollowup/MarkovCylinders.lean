import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.PrefixProbability

/-! Exact base cylinder on the old actual cell coproduct. The subsequent
component/Fubini modules and Results prove higher-depth identification. No
probability normalization is assumed in this base calculation. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

def zeroPrefixIndex : WP.V5.BC.PrefixIndex 0 := ⟨.hole, rfl⟩

theorem zeroPrefixIndex_unique (c : WP.V5.BC.PrefixIndex 0) : c = zeroPrefixIndex := by
  rcases c with ⟨c, hc⟩
  cases c with
  | hole => rfl
  | left u s c =>
    change c.depth + 1 = 0 at hc
    omega
  | right u s c =>
    change c.depth + 1 = 0 at hc
    omega

/-- The old zero-depth density is exactly 1 at every valid incoming type,
including θ=0. No limiting statement or coefficient asymptotic is used. -/
theorem zeroPrefixComponent (θ : SpineType) :
    WP.V5.BC.infinitePrefixComponent θ.val .hole = WP.V5.BC.angleVolume .nil := by
  have hd : WP.V5.BC.infinitePrefixDensity θ.val .hole = fun _ => (1 : ℝ≥0∞) := by
    funext p
    simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug,
      WP.V5.BC.Admissible, WP.V5.BC.localSpineProduct,
      ENNReal.ofReal_one]
    exact ite_eq_left ⟨θ.property.1, θ.property.2⟩
  rw [WP.V5.BC.infinitePrefixComponent, hd]
  change (WP.V5.BC.angleVolume .nil).withDensity (fun _ => 1) = WP.V5.BC.angleVolume .nil
  exact withDensity_one

/-- Base case of the exact actual-coproduct → actual Markov-cylinder bridge. -/
theorem local_product_markov_zero (θ : SpineType) :
    (WP.V5.BC.infinitePrefixMeasure θ.val 0).map (legacyPrefixToData 0) =
      prefixMeasure 0 θ.val := by
  have hsum : WP.V5.BC.infinitePrefixMeasure θ.val 0 =
      (WP.V5.BC.infinitePrefixComponent θ.val .hole).map (Sigma.mk zeroPrefixIndex) := by
    ext A hA
    rw [WP.V5.BC.infinitePrefixMeasure, Measure.sum_apply _ hA]
    apply tsum_eq_single zeroPrefixIndex
    intro c hc
    exact (hc (zeroPrefixIndex_unique c)).elim
  let z : WP.V5.BC.Coordinates (.nil : Shape) := fun i => Fin.elim0 i
  have hvol : WP.V5.BC.angleVolume (.nil : Shape) = Measure.dirac z := by
    unfold WP.V5.BC.angleVolume
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ)))) = Measure.dirac z
    exact @Measure.pi_of_empty (Fin 0) inferInstance inferInstance
      (fun _ => ℝ × ℝ) _ (fun _ => volume) (fun i => Fin.elim0 i)
  have hf : Measurable (legacyPrefixToData 0 ∘ Sigma.mk zeroPrefixIndex) :=
    (measurable_legacyPrefixToData 0).comp (WP.V5.BC.measurable_sigma_inclusion zeroPrefixIndex)
  rw [hsum]
  erw [Measure.map_map (measurable_legacyPrefixToData 0)
    (WP.V5.BC.measurable_sigma_inclusion zeroPrefixIndex), zeroPrefixComponent, hvol,
    Measure.map_dirac' hf]
  change Measure.dirac _ = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)
  congr 1

/-- Zero-depth normalization is established independently of a chosen source. -/
theorem infinite_density_zero_probability (θ : SpineType) :
    IsProbabilityMeasure (WP.V5.BC.infinitePrefixMeasure θ.val 0) := by
  letI : IsProbabilityMeasure ((WP.V5.BC.infinitePrefixMeasure θ.val 0).map
      (legacyPrefixToData 0)) := by
    rw [local_product_markov_zero]
    change IsProbabilityMeasure (Measure.dirac _)
    infer_instance
  exact Measure.isProbabilityMeasure_of_map (measurable_legacyPrefixToData 0).aemeasurable

end WP.V5.Brownian.BC.Common.Followup
