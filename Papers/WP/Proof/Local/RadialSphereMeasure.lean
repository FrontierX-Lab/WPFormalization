import Papers.WP.Proof.Local.RadialMarkedEquality
import Mathlib.Probability.Kernel.RadonNikodym

/-! Radial absolute continuity at a uniform mark via the finite graph exchange. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open SignedPlaneTree OddBridge LimitComparison Boltzmann
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open Measure

open ProbabilityTheory

/-- The occupation-density condition is measurable in the environment. -/
theorem measurableSet_occupation_ac {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (m : Measure T) [IsFiniteMeasure m] (f : Ω × T → ℝ) (hf : Measurable f) :
    MeasurableSet {x : Ω | m.map (fun t => f (x, t)) ≪ (volume : Measure ℝ)} := by
  obtain ⟨v, hv, ha, hb⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  let K := (Kernel.prod Kernel.id (Kernel.const Ω m)).map f
  have he (x : Ω) : K x = m.map (fun t => f (x, t)) := by
    rw [show K = _ from rfl, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  have hg := Kernel.measurableSet_absolutelyContinuous K (Kernel.const Ω v)
  refine hg.congr ?_
  ext x
  simp only [mem_ofPred_eq, he, Kernel.const_apply]
  exact ⟨fun h => h.trans hb, fun h => h.trans ha⟩

theorem ac_translate {g : I → ℝ} (hg : Measurable g)
    (h : (volume : Measure I).map g ≪ (volume : Measure ℝ)) (b : ℝ) :
    (volume : Measure I).map (fun t => g t + b) ≪ (volume : Measure ℝ) := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) b
  have ha := h.map hm.measurable
  rwa [hm.map_eq, Measure.map_map hm.measurable hg] at ha

theorem ae_mapped_ac {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {m : Measure Ω} {n : Measure T} {f : Ω → T} (hf : MeasurePreserving f m n)
    (g : T × I → ℝ) (hg : Measurable g)
    (h : ∀ᵐ x ∂m, (volume : Measure I).map (fun t => g (f x, t)) ≪ (volume : Measure ℝ)) :
    ∀ᵐ y ∂n, (volume : Measure I).map (fun t => g (y, t)) ≪ (volume : Measure ℝ) := by
  rw [← hf.map_eq]
  exact (ae_map_iff hf.measurable.aemeasurable (measurableSet_occupation_ac volume g hg)).mpr h

/-- Any proof of label occupation density gives radial density for the actual quotient,
once the scalar minimum comparison is available. -/
theorem ae_sphere_radial_ac (hMin : PublishedBrownianMinimumDistanceLaw)
    (hOcc : ∀ᵐ w ∂normalizedFiniteSnakeLaw.toMeasure,
      (volume : Measure I).map (fun t => w.2 t) ≪ (volume : Measure ℝ)) :
    ∀ᵐ p ∂(normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)),
      (volume : Measure I).map (fun t => (chainEDistance (finiteTreeSame 1 p.1.1)
        (finiteCost 1 p.1.2) p.2 t).toReal) ≪ (volume : Measure ℝ) := by
  have ht : IsCompact (closure (range planeTripleLaw)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply planeTriple_tight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self _
  obtain ⟨μ, _, φ, hφ, hμ⟩ := ht.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := planeTripleLaw) n))
  have hm := hφ.tendsto_atTop
  obtain ⟨ν, ha, hb, hν⟩ := exists_radial_coupling hm hμ
  have hf : MeasurePreserving Prod.fst ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure ha⟩
  have hs : MeasurePreserving Prod.snd ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hb⟩
  have hu : MeasurePreserving unitSnakePair normalizedFiniteSnakeLaw.toMeasure
      unitSnakePairLaw.toMeasure := ⟨continuous_unitSnakePair.measurable, rfl⟩
  have hz := ae_mapped_ac hu (fun p : UnitPair × I => p.1.2 p.2) (by fun_prop) hOcc
  have ho := observed_pair_marginal hm hμ
  have hl := (measurePreserving_fst.comp (ho.comp hs)).quasiMeasurePreserving.ae hz
  let g (u : (UnitPair × I) × I) := unitPairDistance (u.1.1, u.1.2, u.2)
  have hg : Measurable g := measurable_unitPairDistance.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hpair : ∀ᵐ w ∂ν.toMeasure,
      (volume : Measure I).map (fun t => g ((w.1.1.1, w.1.2), t)) ≪ (volume : Measure ℝ) := by
    filter_upwards [hf.quasiMeasurePreserving.ae (ae_radial_metric_projected hm hμ hMin),
      hl, hν] with w he hz' hn
    change (volume : Measure I).map (fun t => unitPairDistance (w.1.1.1, w.1.2, t)) ≪ _
    rw [← he, hn]
    exact ac_translate w.2.1.1.2.continuous.measurable hz' _
  have hfull := ae_mapped_ac (ho.comp hf) g hg hpair
  filter_upwards [(hu.prod (MeasurePreserving.id (volume : Measure I))).quasiMeasurePreserving.ae
    hfull] with x hx
  change (volume : Measure I).map (fun t => unitPairDistance (unitSnakePair x.1, x.2, t)) ≪ _
    at hx
  simp_rw [unitPairDistance_eq] at hx
  exact hx

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
