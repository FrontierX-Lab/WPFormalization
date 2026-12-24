import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGaussianModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialGaussian

/-! All subcritical Hölder exponents of the original radial lifetime. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set WP.Probability.Wiener
open scoped ENNReal NNReal unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding

theorem measurable_unit_holder (β : ℝ≥0) :
    MeasurableSet {e : C(ℝ, ℝ) | ∃ K : ℝ≥0, HolderOnWith K β e (Icc 0 1)} := by
  let J : Set ℝ := Icc 0 1
  have hClosed (K : ℝ≥0) : IsClosed {e : C(ℝ, ℝ) | HolderOnWith K β e J} := by
    have heq : {e : C(ℝ, ℝ) | HolderOnWith K β e J} =
        ⋂ x : J, ⋂ y : J, {e : C(ℝ, ℝ) | edist (e x) (e y) ≤
          (K : ℝ≥0∞) * edist (x : ℝ) (y : ℝ) ^ (↑β : ℝ)} := by
      ext e
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h x y
        exact h.edist_le x.property y.property
      · intro h x hx y hy
        exact h ⟨x,hx⟩ ⟨y,hy⟩
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (by fun_prop) continuous_const
  have heq : {e : C(ℝ, ℝ) | ∃ K : ℝ≥0, HolderOnWith K β e (Icc 0 1)} =
      ⋃ K : ℕ, {e : C(ℝ, ℝ) | HolderOnWith (K : ℝ≥0) β e J} := by
    ext e
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨K,hK⟩
      obtain ⟨n, hn⟩ := exists_nat_ge K
      exact ⟨n,hK.mono_const hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,hn⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => (hClosed n).measurableSet

private theorem wiener_holder {β : ℝ≥0} (hb : 0 < β) (hp : 2 * β < 1) :
    ∀ᵐ B : C(ℝ≥0, ℝ) ∂standardWienerPathLaw.toMeasure,
      ∃ C : ℝ≥0, HolderOnWith C β B (Icc 0 1) := by
  refine ae_holder_gaussian (μ := standardWienerPathLaw.toMeasure)
    (F := fun t (B : C(ℝ≥0, ℝ)) => B t) (K := 1) ContinuousMap.measurable_eval
    (fun B => B.continuous) ?_ hb hp
  intro s t
  refine ⟨nndist s t,
    coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_sub s t, ?_⟩
  simp

theorem excursion_holder {β : ℝ≥0} (hb : 0 < β) (hp : 2 * β < 1) :
    ∀ᵐ e : C(ℝ, ℝ) ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      ∃ C : ℝ≥0, HolderOnWith C β e (Icc 0 1) := by
  change ∀ᵐ e : C(ℝ, ℝ) ∂radialWienerCoordinatesLaw.map excursionRadialBridge,
    ∃ C : ℝ≥0, HolderOnWith C β e (Icc 0 1)
  refine (ae_map_iff measurable_excursionRadialBridge.aemeasurable
    (measurable_unit_holder β)).mpr ?_
  have hAt (i : Fin 3) : ∀ᵐ B ∂radialWienerCoordinatesLaw,
      ∃ K : ℝ≥0, HolderOnWith K β (B i) (Icc 0 1) :=
    (measurePreserving_eval (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)
      i).quasiMeasurePreserving.ae
      (wiener_holder hb hp)
  filter_upwards [ae_all_iff.mpr hAt] with B hB
  exact holderOnWith_excursionRadialBridge B (by linarith) hB

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
