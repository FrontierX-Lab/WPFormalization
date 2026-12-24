import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowSlots

/-! Open occupancy events and their actual finite probabilities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped unitInterval ENNReal
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

theorem open_mass_gt {Ω : Type*} [TopologicalSpace Ω] {U : Set (Ω × I)}
    (hU : IsOpen U) {v : ℝ} (hv : 0 ≤ v) :
    IsOpen {z : Ω | v < (volume : Measure I).real {s | (z, s) ∈ U}} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  let E : Set I := {s | (z, s) ∈ U}
  have hE : IsOpen E := hU.preimage (continuous_const.prodMk continuous_id)
  have hV : ENNReal.ofReal v < volume E :=
    (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp
      (by rw [ENNReal.toReal_ofReal hv]; exact hz)
  obtain ⟨K, hKE, hK, hK'⟩ := hE.exists_lt_isCompact hV
  have hs : {z} ×ˢ K ⊆ U := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    obtain rfl : w = z := hw
    exact hKE ht
  obtain ⟨A, B, hA, _, hzA, hB, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hs
  refine ⟨A, ?_, hA, hzA (mem_singleton _)⟩
  intro w hw
  have ht := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hK'
  rw [ENNReal.toReal_ofReal hv] at ht
  exact ht.trans_le (measureReal_mono (show K ⊆ {s | (w, s) ∈ U} from
    fun _ h => hsub ⟨hw, hB h⟩))

theorem lowTime_open (r : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    IsOpen {z | v < lowTime r z} :=
  open_mass_gt (U := {q : C(I, ℝ) × I | q.1 q.2 + pathNegativeMinimum q.1 < r})
    (isOpen_lt (continuous_eval.add (pathNegativeMinimum_lipschitz.continuous.comp continuous_fst))
      continuous_const) hv

theorem lowTime_finite {m : ℕ} {R u : ℕ} {r v : ℝ}
    (hv : 0 ≤ v) (hU : (u : ℝ) ≤ v * (m + 1 : ℕ))
    (hr : r + 2 * scale (m + 1) ≤ scale (m + 1) * R) :
    (planeLabelPathLaw (scale (m + 1)) m : Measure C(I, ℝ)).real {z | v < lowTime r z} ≤
      frequency R u (m + 1) := by
  classical
  let _ : MeasurableSpace (PlaneLabelledTree (m + 1)) := ⊤
  let _ : MeasurableSingletonClass (PlaneLabelledTree (m + 1)) := ⟨fun _ => trivial⟩
  let _ : Nonempty (PlaneLabelledTree (m + 1)) :=
    ⟨(uniformPlaneLabelledTree (m + 1)).support_nonempty.choose⟩
  let p := uniformPlaneLabelledTree (m + 1)
  let f := planeLabelPath (Nat.succ_pos m) (scale (m + 1))
  have hmeas : Measurable f := measurable_of_countable _
  let S := {q : PlaneLabelledTree (m + 1) | u ≤ occupancy (originalPlaneSpatialTree q) R}
  have hs : f ⁻¹' {z | v < lowTime r z} ⊆ S := by
    intro q hq
    have he := lt_of_lt_of_le (show v < lowTime r (f q) from hq)
      (lowTime_le_count (Nat.succ_pos m) q hr)
    exact Nat.cast_le.mp (hU.trans ((lt_div_iff₀ (by positivity)).mp he).le)
  change (p.map f).toMeasure.real {z | v < lowTime r z} ≤ _
  rw [measureReal_def, ← PMF.toMeasure_map f p hmeas,
    Measure.map_apply hmeas (lowTime_open r hv).measurableSet]
  apply (measureReal_mono (μ := p.toMeasure) hs).trans
  have hc : Fintype.card S = (highSet R u (m + 1)).card := by
    simp [S, Fintype.card_subtype, highSet]
  change ((PMF.uniformOfFintype (PlaneLabelledTree (m + 1))).toMeasure S).toReal ≤ _
  rw [PMF.toMeasure_uniformOfFintype_apply S (Set.to_countable _).measurableSet,
    hc, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact le_rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
