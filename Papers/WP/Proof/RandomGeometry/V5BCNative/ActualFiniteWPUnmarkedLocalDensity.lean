import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPMarkedLocalDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFreeSubchart

/-! Exact local density descends through the original measured quotient
on each actual finite chart with trivial marked isotropy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.FiniteForestGeometry

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {h : WP.Stable g n}

/-- An injective measured piece of the actual origin's quotient can be
restricted to any measurable smaller actual piece. -/
theorem actual_finite_wp_restrict_measured_free_chart
    (W : ClassicalWPTypeSource B g n h)
    {U V : Set (MarkedClass W.referencePeripheral)} (hUV : U ⊆ V)
    (hImg : MeasurableSet (W.q '' U)) (hi : InjOn W.q V)
    (hMeasure : (G.wpMeasure g n (fun _ => 0)).restrict (W.q '' V) =
      ((markedFNMeasure W.fn).restrict V).map W.q) :
    (G.wpMeasure g n (fun _ => 0)).restrict (W.q '' U) =
      ((markedFNMeasure W.fn).restrict U).map W.q := by
  have hSet : W.q ⁻¹' (W.q '' U) ∩ V = U := by
    ext z
    constructor
    · rintro ⟨⟨t,ht,he⟩,hz⟩
      exact hi (hUV ht) hz he ▸ ht
    · exact fun hz => ⟨⟨z,hz,rfl⟩,hUV hz⟩
  have hr := congrArg (fun μ : Measure (G.Moduli g n (fun _ => 0)) =>
    μ.restrict (W.q '' U)) hMeasure
  rwa [Measure.restrict_restrict hImg,inter_eq_left.mpr (image_mono hUV),
    Measure.restrict_map W.q_measurable hImg,
    Measure.restrict_restrict (W.q_measurable hImg),hSet] at hr

/-- The original marked intrinsic pullback on a free chart determines
the unmarked source measure with the reciprocal normalization. -/
theorem actual_finite_wp_unmarked_local_density
    (W : ClassicalWPTypeSource B g n h) {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hcTop : c ≠ ⊤)
    {U : Set (MarkedClass W.referencePeripheral)} (hU : MeasurableSet U)
    (ψ : MarkedClass W.referencePeripheral → X) (φ : X → G.Moduli g n (fun _ => 0))
    (hψ : AEMeasurable ψ ((markedFNMeasure W.fn).restrict U)) (hφ : Measurable φ)
    (hInverse : ∀ m ∈ U, φ (ψ m) = W.q m)
    (hMarked : ((markedFNMeasure W.fn).restrict U).map ψ = c • ν)
    (hUnmarked : (G.wpMeasure g n (fun _ => 0)).restrict (W.q '' U) =
      ((markedFNMeasure W.fn).restrict U).map W.q) :
    ν.map φ = c⁻¹ • (G.wpMeasure g n (fun _ => 0)).restrict (W.q '' U) := by
  have hMap := congrArg (Measure.map φ) hMarked
  rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hψ,
    Measure.map_smul c hφ.aemeasurable] at hMap
  have hEq : φ ∘ ψ =ᵐ[((markedFNMeasure W.fn).restrict U)] W.q := by
    filter_upwards [ae_restrict_mem hU] with m hm
    exact hInverse m hm
  rw [Measure.map_congr hEq,←hUnmarked] at hMap
  have he := congrArg (fun μ : Measure (G.Moduli g n (fun _ => 0)) => c⁻¹ • μ) hMap
  simpa only [smul_smul,ENNReal.inv_mul_cancel hc₀ hcTop,one_smul] using he.symm

end WP.V5.Brownian.BC.FiniteForestGeometry
