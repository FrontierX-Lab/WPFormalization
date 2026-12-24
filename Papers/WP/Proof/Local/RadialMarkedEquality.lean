import Papers.WP.Proof.Local.RadialProjectedPair
import Batteries.Tactic.OpenPrivate

/-! The scalar minimum identity forces equality of the two marked radial measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open SignedPlaneTree OddBridge LimitComparison Boltzmann
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open Measure

open private ordered_eq from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientScalar

def radialMetric (x : Observation × I) : ℝ := x.1.1.2 (x.2, x.1.2)

def radialProjection (x : Observation × I) : ℝ :=
  unitPairDistance (x.1.1.1, x.1.2, x.2)

theorem measurable_radialMetric : Measurable radialMetric :=
  (show Continuous radialMetric by unfold radialMetric; fun_prop).measurable

theorem measurable_radialProjection : Measurable radialProjection :=
  measurable_unitPairDistance.comp
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure RadialTriple}
variable (hφ : Tendsto φ atTop atTop)
  (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))

include hφ hμ in
theorem observed_pair_marginal :
    MeasurePreserving (fun p : Observation => (p.1.1, p.2))
      (μ.prod unitTimeLaw).toMeasure (unitSnakePairLaw.toMeasure.prod volume) :=
  (show MeasurePreserving Prod.fst μ.toMeasure unitSnakePairLaw.toMeasure from
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (triple_limit_pair hφ hμ)⟩).prod
    (MeasurePreserving.id (volume : Measure I))

include hφ hμ in
theorem radialProjection_law :
    ((μ.prod unitTimeLaw).toMeasure.prod volume).map radialProjection =
      (normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map
        originalZeroRootDistance := by
  let a := ((observed_pair_marginal hφ hμ).prod (MeasurePreserving.id (volume : Measure I)))
  have b := (measurePreserving_prodAssoc _ _ _).comp a
  rw [← unitPairDistance_law, volume_eq_prod, ← b.map_eq,
    Measure.map_map measurable_unitPairDistance b.measurable]
  rfl

include hφ hμ in
theorem radialMetric_law :
    ((μ.prod unitTimeLaw).toMeasure.prod volume).map radialMetric =
      normalizedFiniteSnakeLaw.toMeasure.map (fun w : RealCode => -minimumLabelValue w.2) := by
  obtain ⟨ν, ha, hb, hν⟩ := exists_radial_coupling hφ hμ
  have hf : MeasurePreserving Prod.fst ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure ha⟩
  have hs : MeasurePreserving Prod.snd ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hb⟩
  have a := hf.prod (MeasurePreserving.id (volume : Measure I))
  have bm := measurePreserving_fst.comp (observed_pair_marginal hφ hμ)
  have b := (show MeasurePreserving (fun p : Observation => p.1.1)
      (μ.prod unitTimeLaw).toMeasure unitSnakePairLaw.toMeasure from
    bm).comp hs
  have c := b.prod (MeasurePreserving.id (volume : Measure I))
  rw [← labelRadius_law, ← a.map_eq, ← c.map_eq,
    Measure.map_map measurable_radialMetric a.measurable,
    Measure.map_map measurable_labelRadius c.measurable]
  ext s h
  rw [Measure.map_apply (measurable_radialMetric.comp a.measurable) h,
    Measure.map_apply (measurable_labelRadius.comp c.measurable) h,
    Measure.prod_apply ((measurable_radialMetric.comp a.measurable) h),
    Measure.prod_apply ((measurable_labelRadius.comp c.measurable) h)]
  apply lintegral_congr_ae
  filter_upwards [hν] with x hx
  have e := congrArg (fun m : Measure ℝ => m s) hx
  rw [Measure.map_apply (by fun_prop) h, Measure.map_apply (by fun_prop) h] at e
  exact e

include hφ hμ in
theorem ae_radial_metric_projected (hMin : PublishedBrownianMinimumDistanceLaw) :
    ∀ᵐ p ∂(μ.prod unitTimeLaw).toMeasure,
      (volume : Measure I).map (fun t => p.1.2 (t, p.2)) =
        (volume : Measure I).map (fun t => unitPairDistance (p.1.1, p.2, t)) := by
  let ν := (μ.prod unitTimeLaw).toMeasure.prod (volume : Measure I)
  have e : ν.map radialMetric = ν.map radialProjection :=
    (radialMetric_law hφ hμ).trans
      (((publishedBrownianMinimumDistanceLaw_iff_original_scalar.mp hMin)).trans
        (radialProjection_law hφ hμ).symm)
  have hf : MeasurePreserving (fun p : Observation × I => p.1.1) ν μ.toMeasure :=
    measurePreserving_fst.comp measurePreserving_fst
  have hle : radialMetric ≤ᵐ[ν] radialProjection := by
    filter_upwards [hf.quasiMeasurePreserving.ae (ae_triple_geometry hφ hμ)] with p hp
    have hh (a : RadialTriple) (s t : I) : dist (projection a s) (projection a t) =
        unitPairDistance (a.1, t, s) := dist_comm _ _
    exact (hp.2.1 p.2 p.1.2).trans_eq (hh p.1.1 p.2 p.1.2)
  exact (Measure.ae_ae_of_ae_prod (ordered_eq ν radialMetric radialProjection
    measurable_radialMetric measurable_radialProjection hle e)).mono
      fun _ h => Measure.map_congr h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
