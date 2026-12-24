import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAnalyticDefectNull

/-! Countable exceptional-locus control only needs analytic actual twist fibres and continuity
for their zero-locus representatives in the remaining local coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Topology

namespace WP.V5.Brownian.BC

set_option maxHeartbeats 1650000 in
-- The selected nonzero-witness fibres form an open domain for the ordinary Fubini theorem.
/-- In a genuine product chart, every analytic fibre with a demonstrated nonzero value
has a null zero set. The other coordinates require only continuity of the zero-locus readout. -/
theorem real_analytic_contact_fibres_null_on_nonzero_fibres
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (J : Set ℝ) (U : Set Y) (hJ : IsOpen J) (hU : IsOpen U)
    (hConn : IsPreconnected J) (f : ℝ × Y → ℝ) (hF : ContinuousOn f (J ×ˢ U))
    (hFibres : ∀ y ∈ U, ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g J ∧
      ∀ t ∈ J, f (t, y) = 0 ↔ g t = 0) :
    ((volume : Measure ℝ).restrict J).prod ν
      {x | x.1 ∈ J ∧ x.2 ∈ U ∧ f x = 0 ∧ ∃ t ∈ J, f (t,x.2) ≠ 0} = 0 := by
  let V : Set Y := {y | y ∈ U ∧ ∃ t ∈ J, f (t, y) ≠ 0}
  have hJU : IsOpen (J ×ˢ U) := hJ.prod hU
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨hy,t,ht,hValue⟩ := hy
    have hFAt := (hF (t, y) ⟨ht,hy⟩).continuousAt (hJU.mem_nhds ⟨ht,hy⟩)
    have hYAt : ContinuousAt (fun z : Y => f (t,z)) y :=
      hFAt.comp (continuous_const.prodMk continuous_id).continuousAt
    apply mem_of_superset (inter_mem (hU.mem_nhds hy) (hYAt (isOpen_ne.mem_nhds hValue)))
    intro z hz
    exact ⟨hz.1,t,ht,hz.2⟩
  let B : Set (ℝ × Y) := {x | x.1 ∈ J ∧ x.2 ∈ V ∧ f x = 0}
  have hBad : MeasurableSet B := by
    have hOpen : IsOpen {x : ℝ × Y | (x.1 ∈ J ∧ x.2 ∈ V) ∧ f x ≠ 0} := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have hu : x ∈ J ×ˢ U := ⟨hx.1.1,hx.1.2.1⟩
      have hCo := (hF x hu).continuousAt (hJU.mem_nhds hu)
      exact inter_mem ((hJ.prod hV).mem_nhds hx.1) (hCo (isOpen_ne.mem_nhds hx.2))
    have hEq : B = (J ×ˢ V) \ {x : ℝ × Y | (x.1 ∈ J ∧ x.2 ∈ V) ∧ f x ≠ 0} := by
      ext x
      simp only [B,mem_ofPred_eq,Set.mem_sdiff,mem_prod,not_and,not_ne_iff]
      tauto
    rw [hEq]
    exact (hJ.prod hV).measurableSet.diff hOpen.measurableSet
  have hSlice (y : Y) : ((volume : Measure ℝ).restrict J) ((fun t => (t, y)) ⁻¹' B) = 0 := by
    by_cases hy : y ∈ V
    · obtain ⟨g,hg,hEq⟩ := hFibres y hy.1
      obtain ⟨t,ht,hValue⟩ := hy.2
      have hgValue : g t ≠ 0 := fun he => hValue ((hEq t ht).mpr he)
      have hAe := real_analytic_interval_ae_ne_zero J hJ.measurableSet hConn g hg ⟨t,ht,hgValue⟩
      have hZero : ((volume : Measure ℝ).restrict J) {t | g t = 0} = 0 := by
        simpa only [ae_iff,not_ne_iff] using hAe
      apply measure_mono_null _ hZero
      intro r hr
      exact (hEq r hr.1).mp hr.2.2
    · have he : (fun t => (t, y)) ⁻¹' B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun t ht => hy ht.2.1
      rw [he,measure_empty]
  have hVol : ((volume : Measure ℝ).restrict J).prod ν B = 0 := by
    rw [Measure.prod_apply_symm hBad]
    simp only [hSlice,lintegral_zero]
  have hEq : B = {x | x.1 ∈ J ∧ x.2 ∈ U ∧ f x = 0 ∧ ∃ t ∈ J, f (t,x.2) ≠ 0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.1.1,hx.2.2,hx.2.1.2⟩,
      fun hx => ⟨hx.1,⟨hx.2.1,hx.2.2.2⟩,hx.2.2.1⟩⟩
  rwa [hEq] at hVol

end WP.V5.Brownian.BC
