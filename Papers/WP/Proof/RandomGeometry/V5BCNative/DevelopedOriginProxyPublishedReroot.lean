import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyRerootSaturation
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyLabelMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.NormalizedFiniteSnake

/-! The Brownian sphere part of BC Proposition 43 uses the global
label minimum on the unchanged normalized snake. The other rerooting
identity in that proposition is about the limit of the finite WP
surfaces and is independent of the Brownian sphere identity here. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.BC

open TangentCoding

private abbrev ContourMarkPair := (C(ℝ, ℝ) × C(ℝ, ℝ)) × (I × I)

private def minimumRootMarks (x : ContourMarkPair) : ContourMarkPair :=
  (x.1, (originalContourLabelFirstMinimum x.1.2, x.2.1))

private theorem measurable_minimumRootMarks : Measurable minimumRootMarks :=
  measurable_fst.prodMk ((measurable_originalContourLabelFirstMinimum.comp measurable_fst.snd).prodMk
    measurable_snd.fst)

private def originalSnakeDistance (x : ContourMarkPair) : ℝ :=
  (chainEDistance (finiteTreeSame 1 x.1.1) (finiteCost 1 x.1.2) x.2.1 x.2.2).toReal

private theorem measurable_originalSnakeDistance : Measurable originalSnakeDistance :=
  ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)

/-- The scalar distance consequence of the classical measured
Brownian sphere re-rooting law, on the explicit unit snake law.
The marked endpoint on the left is its actual global label minimum.
See Le Gall, *Geodesic stars in random geometry*, Proposition 3
and (13), or Angel–Jacob–Kolesnik–Miermont, §3.2. -/
def PublishedBrownianMinimumDistanceLaw : Prop :=
  let Q := (normalizedFiniteSnakeLaw : Measure (C(ℝ, ℝ) × C(ℝ, ℝ))).prod
    (volume : Measure (I × I))
  Q.map (originalSnakeDistance ∘ minimumRootMarks) = Q.map originalSnakeDistance

/-- Apply the published minimum-root comparison to the Brownian
code of any joint finite WP extraction. The normalized snake marginal
is exact and the two extra marks keep their independent volume law.
The common factor (1/2) in BC's kernel is introduced after the law. -/
theorem actual_normalized_chain_minimum_reroot_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (code : Ω → (C(ℝ, ℝ) × C(ℝ, ℝ))) (hCode : Measurable code)
    (hMarginal : P.map code = (normalizedFiniteSnakeLaw : Measure (C(ℝ, ℝ) × C(ℝ, ℝ))))
    (hPublished : PublishedBrownianMinimumDistanceLaw) :
    IdentDistrib
      (fun x : Ω × (I × I) => originalOrdinaryChainKernel (code x.1).1 (code x.1).2 x.2)
      (fun x : Ω × (I × I) => originalOrdinaryChainKernel (code x.1).1 (code x.1).2
        (originalContourLabelFirstMinimum (code x.1).2, x.2.1))
      (P.prod volume) (P.prod volume) := by
  let f : Ω × (I × I) → ContourMarkPair := Prod.map code id
  have hf : Measurable f := hCode.prodMap measurable_id
  have hp : (P.prod volume).map f =
      (normalizedFiniteSnakeLaw : Measure (C(ℝ, ℝ) × C(ℝ, ℝ))).prod
        (volume : Measure (I × I)) := by
    rw [← map_prod_map _ _ hCode measurable_id, Measure.map_id, hMarginal]
  let scale : ℝ → ℝ := fun d => (1/2:ℝ) * d
  have hScale : Measurable scale := measurable_const.mul measurable_id
  let distPair := scale ∘ originalSnakeDistance
  have hDist : Measurable distPair := hScale.comp measurable_originalSnakeDistance
  have hReroot := hDist.comp measurable_minimumRootMarks
  refine ⟨(hDist.comp hf).aemeasurable, (hReroot.comp hf).aemeasurable, ?_⟩
  change (P.prod volume).map (distPair ∘ f) =
    (P.prod volume).map ((distPair ∘ minimumRootMarks) ∘ f)
  rw [← Measure.map_map hDist hf, ← Measure.map_map hReroot hf, hp]
  unfold PublishedBrownianMinimumDistanceLaw at hPublished
  have hScaled := congrArg (Measure.map scale) hPublished.symm
  rw [Measure.map_map hScale measurable_originalSnakeDistance,
    Measure.map_map hScale (measurable_originalSnakeDistance.comp measurable_minimumRootMarks)] at hScaled
  exact hScaled

end WP.V5.Brownian.BC
