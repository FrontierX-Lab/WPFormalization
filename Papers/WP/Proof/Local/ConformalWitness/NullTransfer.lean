import Papers.WP.Proof.Local.ConformalWitness.FullWindows
import Papers.WP.Proof.Local.FiniteFactorial.EventTV

/-! Single-window TV convergence transfers vanishing finite geometric events
and hence their countable union. Both laws are EXISTING actual group laws;
no limit-law existence or genus/area conclusion is assumed or asserted. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowGroup

/-- Event probabilities converge to the existing target law under the
original event-supremum convention for total variation. -/
theorem null_of_tv_and_vanishing {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (nu : ℕ → Measure X) [IsFiniteMeasure mu]
    [∀ k, IsFiniteMeasure (nu k)] (B : Set X) (hB : MeasurableSet B)
    (hTV : Tendsto (fun k => totalVariationDistance (nu k) mu) atTop (𝓝 0))
    (hzero : Tendsto (fun k => ((nu k) B).toReal) atTop (𝓝 0)) : mu B = 0 := by
  have ha : Tendsto (fun k => |((nu k) B).toReal - (mu B).toReal|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun k => event_le_totalVariationDistance
      (nu k) mu B hB) hTV
  have hd : Tendsto (fun k => ((nu k) B).toReal - (mu B).toReal) atTop (𝓝 0) :=
    by simpa only [← Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero).mpr ha
  have hd' := hzero.sub (tendsto_const_nhds (x := (mu B).toReal))
  have he := tendsto_nhds_unique hd' hd
  have hz : (mu B).toReal = 0 := by linarith
  exact ((ENNReal.toReal_eq_zero_iff (mu B)).mp hz).resolve_right (measure_ne_top mu B)

/-- Exact countable-window null transfer for a genuine finite PSL pattern.
Statistical assumptions are only single-window TV and the corresponding
prelimit finite-window event tending to zero. -/
theorem groupHasTuple_null_of_window_tv (j : ℕ) (P : Set (Fin j → PSL2))
    (hP : MeasurableSet P) (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hTV : ∀ n : ℕ, Tendsto (fun k => totalVariationDistance
      (Measure.map (fun Gamma => actualFullWindow Gamma n) (nu k))
      (Measure.map (fun Gamma => actualFullWindow Gamma n) mu)) atTop (𝓝 0))
    (hzero : ∀ n : ℕ, Tendsto (fun k =>
      ((Measure.map (fun Gamma => actualFullWindow Gamma n) (nu k))
        {q | hasTuple j P q}).toReal) atTop (𝓝 0)) :
    mu {Gamma | groupHasTuple j P Gamma} = 0 := by
  rw [groupHasTuple_eq_iUnion]
  apply measure_iUnion_null
  intro n
  have h := null_of_tv_and_vanishing
    (Measure.map (fun Gamma => actualFullWindow Gamma n) mu)
    (fun k => Measure.map (fun Gamma => actualFullWindow Gamma n) (nu k))
    {q | hasTuple j P q} (measurableSet_hasTuple j P hP) (hTV n) (hzero n)
  rwa [Measure.map_apply (measurable_actual_full_window n)
    (measurableSet_hasTuple j P hP)] at h

/-- Countably many geometric screens may be transferred simultaneously;
there is no uncountable intersection of almost-sure properties. -/
theorem screened_groupHasTuple_null_of_window_tv (j : ℕ)
    (P : ℕ → Set (Fin j → PSL2)) (hP : ∀ m, MeasurableSet (P m))
    (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hTV : ∀ n : ℕ, Tendsto (fun k => totalVariationDistance
      (Measure.map (fun Gamma => actualFullWindow Gamma n) (nu k))
      (Measure.map (fun Gamma => actualFullWindow Gamma n) mu)) atTop (𝓝 0))
    (hzero : ∀ m n : ℕ, Tendsto (fun k =>
      ((Measure.map (fun Gamma => actualFullWindow Gamma n) (nu k))
        {q | hasTuple j (P m) q}).toReal) atTop (𝓝 0)) :
    mu {Gamma | ∃ m, groupHasTuple j (P m) Gamma} = 0 := by
  have he : {Gamma : SurfaceGroup | ∃ m, groupHasTuple j (P m) Gamma} =
      ⋃ m : ℕ, {Gamma | groupHasTuple j (P m) Gamma} := by
    ext Gamma
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact measure_iUnion_null fun m =>
    groupHasTuple_null_of_window_tv j (P m) (hP m) mu nu hTV (hzero m)

end WP.V5.Local.ConformalWitness
