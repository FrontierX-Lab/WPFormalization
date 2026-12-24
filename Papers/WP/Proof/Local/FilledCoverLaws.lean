import Papers.WP.Proof.Local.FilledVolumeWindow
import Papers.WP.Proof.Local.FilledAreaCutoffs
import Papers.WP.Proof.Local.FilledCoverGHP
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledAreaDictionary

/-! Uniform estimates on the original filled WP balls. Both laws use the same
root observation. No measurable selection of a graph or a cutoff is needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology UpperHalfPlane
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Statements
open WP.V5.Local.QuotientClassBorel WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.External WP.External.HyperbolicPacking

namespace WP.V5.Spectral.PlanarCutoffs
open SphereNet

theorem good_ball_of_cover (X : ProperPointedMeasured) [CompactSpace X] {δ R E : ℝ}
    (hδ : 0 < δ) (h : HasCoverCutoff X.root δ R E) (r : ℝ≥0) :
    measuredBall (toProperGHP X) r ∈ goodBall δ R E := by
  rw [measuredBall_mk_proved]
  obtain ⟨f,n,s,K,hf,hp,hz,hs,hl,hE⟩ := h
  obtain ⟨k,hk⟩ := cover_certificate X.root hδ f s K hf hp hz hs hl hE
  exact mem_iUnion₂.mpr ⟨n,k,X.closedBall r,rfl,pull_certSet hk
    (Subtype.val : Metric.closedBall X.root (r : ℝ) → X)⟩

def coverFailure (δ R E : ℝ) (r : ℝ≥0) : Set ProperGHP :=
  (fun x => measuredBall x r) ⁻¹' (goodBall δ R E ∩ smallVolumeWindow δ)ᶜ

theorem measurable_coverFailure (δ R E : ℝ) (r : ℝ≥0) :
    MeasurableSet (coverFailure δ R E r) :=
  (show Measurable (fun x => measuredBall x r) from measurable_properClosedBall r)
    ((measurable_goodBall δ R E).inter (smallVolumeWindow_measurable δ)).compl

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {n : ℕ} (hs : WP.Stable 0 n)

theorem new_root_event_le
    (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → ProperGHP)
    (hNew : AEMeasurable (newFilledRootKernel W hs S) (wpProbability G 0 n))
    (D : Set ProperGHP) (hD : MeasurableSet D) (b : ℝ)
    (h : ∀ X, newFilledRootKernel W hs S X D ≤ ENNReal.ofReal b * wpModifiedArea W hs X) :
    newFilledRootLaw W hs S D ≤ ENNReal.ofReal b := by
  let μ := wpProbability G 0 n
  let m := ∫⁻ X, wpModifiedArea W hs X ∂μ
  rw [newFilledRootLaw, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hD hNew]
  calc
    _ ≤ m⁻¹ * ∫⁻ X, ENNReal.ofReal b * wpModifiedArea W hs X ∂μ :=
      mul_le_mul_of_nonneg_left (lintegral_mono h) bot_le
    _ = (m⁻¹ * m) * ENNReal.ofReal b := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_left_comm _ _ _ |>.trans (mul_comm _ _)
    _ ≤ _ := mul_le_of_le_one_left' (ENNReal.inv_mul_le_one m)

set_option maxHeartbeats 750000 in
-- Both the rerooted metric and the unnormalized measure are definitionally
-- those of the original physical filled surface.
theorem wp_uniform_cover
    (Q : QuotientClassicalGeometry) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ u : ℝ, 1 < u → 24 ≤ c * Real.log u →
      ∀ (r : ℝ≥0) (n : ℕ) (hs : WP.Stable 0 n),
        newFilledRootLaw W hs (wpFilledProperGHPObservation W hs)
          (coverFailure δ ((8 * (c⁻¹ * u) + 4) * δ)
            ((4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u))) r) ≤
              ENNReal.ofReal (96 * (c⁻¹ * resistanceFailureRate u)) := by
  obtain ⟨δ,c,hδ,hc,hg⟩ := actual_filled_good_area
  refine ⟨δ,c,hδ,hc,?_⟩
  intro u hu hcu r n hn
  have hu0 : 0 < u := by linarith
  have hb : 0 ≤ 96 * (c⁻¹ * resistanceFailureRate u) := by
    have hl := Real.log_pos hu
    unfold resistanceFailureRate
    positivity
  refine new_root_event_le W hn _ (measurable_wp_filled_root_kernels W hn Q).2.aemeasurable _
    (measurable_coverFailure _ _ _ _) _ ?_
  intro X
  let C := (W.typeData 0 n hn).sourceCusps X
  let _ := C.discrete
  let _ := C.free
  let _ : MeasurableSpace (FilledWPSphere W hn X) := borel _
  let _ : BorelSpace (FilledWPSphere W hn X) := ⟨rfl⟩
  let p₀ := oldPoint C.lift.group
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group UpperHalfPlane.I)
  let Y := sourcePointed C p₀
  let _ : MetricSpace Y := Y.metric
  let _ : MeasurableSpace Y := borel _
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hcomp,hvol,hd⟩ := hg _ n C p₀
    (wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping W n hn X)
  obtain ⟨B,hB,hsmall,hgood⟩ := hd u hu hcu
  have hbound := ENNReal.ofReal_le_ofReal hsmall
  rw [ENNReal.ofReal_mul hb, ofReal_measureReal, ofReal_measureReal] at hbound
  unfold newFilledRootKernel
  rw [Measure.map_apply (measurable_wpFilledProperGHPObservation W hn X)
    (measurable_coverFailure _ _ _ _)]
  refine le_trans (measure_mono ?_) hbound
  intro x hx
  by_contra hx'
  let Z := sourcePointed C x
  let _ : CompactSpace Z := hcomp
  apply hx
  refine ⟨good_ball_of_cover Z hδ (hgood x hx') r,?_⟩
  change measuredBall (toProperGHP Z) r ∈ smallVolumeWindow δ
  rw [measuredBall_mk_proved]
  apply volumeWindow_of_finite
  intro y
  have hh := ENNReal.ofReal_le_ofReal (hvol y (5 * δ) (by positivity) le_rfl).2
  rw [ofReal_measureReal] at hh
  exact hh

end WP.V5.Spectral.PlanarCutoffs
