import Papers.WP.Proof.Local.BorderedSource.FrickeExhaustion
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.MixedCapMarking
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.FixedDensityLimit
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.IntegratedDensityBound

/-! Compact cutoffs remove uniformly small mass from the actual fixed-type
bordered WP fibre law with bounded varying waist weights. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Spectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {k : ℕ} {hst : WP.Stable 0 (k+1)} {R : ClassicalWPTypeSource SB 0 (k+1) hst}
  {C : ClassicalBorderedTypeSource R}

private theorem one_waist_kernel_univ
    (J : JointBorderedTypeSource C (oneWaistFace k)) (L : LengthFace (k+1) (oneWaistFace k)) :
    J.kernel L univ = G.wpMeasure 0 (k+1) L.val univ := by
  rw [J.kernel_at,Measure.map_apply (measurable_moduliSlice R.referencePeripheral L) MeasurableSet.univ,
    preimage_univ,← C.measure_map L.val L.nonnegative,
    Measure.map_apply (C.toOriginal L.val L.nonnegative).measurable MeasurableSet.univ,preimage_univ]

/-- Uniform compact removal for the original genus-zero fibre laws
on the bounded one-waist face. The same compact sequence works for every
family of exterior length weights uniformly bounded on the parameter law. -/
theorem actual_one_waist_fricke_fibre_tightness
    (J : JointBorderedTypeSource C (oneWaistFace k))
    [T2Space (TotalModuli R.referencePeripheral (oneWaistFace k))]
    [LocallyCompactSpace (TotalModuli R.referencePeripheral (oneWaistFace k))]
    (ω : Measure (LengthFace (k+1) (oneWaistFace k))) [IsFiniteMeasure ω]
    (L₀ : ℝ) (hBox : ∀ᵐ L ∂ω, (∑ i, L.val i) ≤ L₀) :
    ∃ σ : ℕ → Set (TotalModuli R.referencePeripheral (oneWaistFace k)),
      Monotone σ ∧ (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ B ε : ℝ≥0∞, B ≠ ⊤ → 0 < ε →
        ∀ᶠ i in atTop, ∀ w : LengthFace (k+1) (oneWaistFace k) → ℝ≥0∞,
          (∀ᵐ L ∂ω, w L ≤ B) →
          (∫⁻ L, w L * J.kernel L (σ i)ᶜ ∂ω) < ε := by
  obtain ⟨σ,hMono,hσ,hAll⟩ :=
    total_fricke_exhaustion_of_locallyCompact_topology R.referencePeripheral (oneWaistFace k)
  let ν := ω.bind (fun L => J.kernel L)
  let K := ENNReal.ofReal (cuspVolume G 0 (k+1) * Real.exp (L₀/2))
  have hMass (L : LengthFace (k+1) (oneWaistFace k)) (hL : (∑ i, L.val i) ≤ L₀) :
      J.kernel L univ ≤ K := by
    rw [one_waist_kernel_univ J L,← ENNReal.ofReal_toReal (G.finite_volume 0 (k+1) L.val hst L.nonnegative)]
    apply ENNReal.ofReal_le_ofReal
    exact (actual_stable_boundary_upper G 0 (k+1) hst (by omega) L.val L.nonnegative).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ENNReal.toReal_nonneg)
  have hFinite : ν univ < ⊤ := by
    rw [show ν univ = ∫⁻ L, J.kernel L univ ∂ω from
      Measure.bind_apply MeasurableSet.univ J.kernel.measurable.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (hBox.mono hMass)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let : IsFiniteMeasure ν := ⟨hFinite⟩
  have hInter : (⋂ i, (σ i)ᶜ) = ∅ := by
    rw [← compl_iUnion,hAll,compl_univ]
  have hAnti : Antitone (fun i => (σ i)ᶜ) := fun _ _ h => compl_subset_compl.mpr (hMono h)
  have hLim := tendsto_measure_iInter_atTop (μ := ν)
    (fun i => (hσ i).2.compl.nullMeasurableSet) hAnti ⟨0,measure_ne_top _ _⟩
  rw [hInter,measure_empty] at hLim
  refine ⟨σ,hMono,hσ,hAll,?_⟩
  intro B ε hB hε
  have hBlim : Tendsto (fun i => B * ν (σ i)ᶜ) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (ENNReal.Tendsto.const_mul hLim (a := B) (Or.inr hB))
  filter_upwards [hBlim.eventually (gt_mem_nhds hε)] with i hi
  intro w hw
  calc
    _ ≤ ∫⁻ L, B * J.kernel L (σ i)ᶜ ∂ω :=
      lintegral_mono_ae (hw.mono (fun L hL => mul_le_mul_of_nonneg_right hL zero_le))
    _ = B * (∫⁻ L, J.kernel L (σ i)ᶜ ∂ω) := lintegral_const_mul' B (fun L => J.kernel L (σ i)ᶜ) hB
    _ = B * ν (σ i)ᶜ := congrArg (B * ·)
      (Measure.bind_apply (hσ i).2.compl J.kernel.measurable.aemeasurable).symm
    _ < ε := hi

open WP.V5.Local.ConformalWitness.BadCapMultiplicity

/-- The original conditional cap fibre and literal prelimit one-waist
intensity give asymptotically uniform compact removal. Each mask is
taken on the actual fixed-cusp, positive-waist moduli quotient. -/
theorem actual_fixed_cap_waist_fricke_density_tight
    {j : ℕ} {hstable : WP.Stable 0 (j+3)} {ref : ClassicalWPTypeSource SB 0 (j+3) hstable}
    {D : ClassicalBorderedTypeSource ref} (J : JointBorderedTypeSource D (oneWaistFace (j+2)))
    [T2Space (TotalModuli ref.referencePeripheral (oneWaistFace (j+2)))]
    [LocallyCompactSpace (TotalModuli ref.referencePeripheral (oneWaistFace (j+2)))]
    (ω : Measure (LengthFace (j+3) (oneWaistFace (j+2)))) [IsFiniteMeasure ω]
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (hBox : ∀ᵐ L ∂ω, L.val (Fin.last (j+2)) ∈ Icc 0 L₀)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ σ : ℕ → Set (TotalModuli ref.referencePeripheral (oneWaistFace (j+2))),
      Monotone σ ∧ (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        (∫⁻ L, ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j+2) (L.val (Fin.last (j+2)))) *
          ((J.kernel L univ)⁻¹ * J.kernel L (σ i)ᶜ) ∂ω) < ε := by
  obtain ⟨σ,hMono,hσ,hAll⟩ := total_fricke_exhaustion_of_locallyCompact_topology
    ref.referencePeripheral (oneWaistFace (j+2))
  refine ⟨σ,hMono,hσ,hAll,?_⟩
  let v (i : ℕ) (L : LengthFace (j+3) (oneWaistFace (j+2))) : ℝ≥0∞ :=
    (J.kernel L univ)⁻¹ * J.kernel L (σ i)ᶜ
  have hMeas (i : ℕ) : Measurable (v i) :=
    (J.kernel.measurable_coe MeasurableSet.univ).inv.mul (J.kernel.measurable_coe (hσ i).2.compl)
  have hAnti : Antitone (fun i => (σ i)ᶜ) := fun _ _ h => compl_subset_compl.mpr (hMono h)
  have hInter : ⋂ i, (σ i)ᶜ = ∅ := by rw [← compl_iUnion,hAll,compl_univ]
  have hUnit (L : LengthFace (j+3) (oneWaistFace (j+2))) :
      (J.kernel L univ) ≠ ⊤ := by
    rw [one_waist_kernel_univ J L]
    exact G.finite_volume 0 (j+3) L.val hstable L.nonnegative
  have hVBound (i : ℕ) (L : LengthFace (j+3) (oneWaistFace (j+2))) : v i L ≤ 1 := by
    by_cases hz : J.kernel L univ = 0
    · have hZero := measure_mono_null (subset_univ ((σ i)ᶜ)) hz
      simp [v,hZero]
    · calc
        _ ≤ (J.kernel L univ)⁻¹ * J.kernel L univ :=
          mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
        _ = 1 := ENNReal.inv_mul_cancel hz (hUnit L)
  have hVLim (L : LengthFace (j+3) (oneWaistFace (j+2))) : Tendsto (fun i => v i L) atTop (𝓝 0) := by
    by_cases hz : J.kernel L univ = 0
    · have hZero (i : ℕ) := measure_mono_null (subset_univ ((σ i)ᶜ)) hz
      simp only [v,hZero,mul_zero,tendsto_const_nhds]
    · have hμ := tendsto_measure_iInter_atTop (μ := J.kernel L)
        (fun i => (hσ i).2.compl.nullMeasurableSet) hAnti
        ⟨0,ne_top_of_le_ne_top (hUnit L) (measure_mono (subset_univ _))⟩
      rw [hInter,measure_empty] at hμ
      simpa only [v,Function.comp_def,mul_zero] using
        (ENNReal.Tendsto.const_mul (a := (J.kernel L univ)⁻¹) hμ
          (Or.inr (ENNReal.inv_ne_top.mpr hz)))
  have hVInt : Tendsto (fun i => ∫⁻ L, v i L ∂ω) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := ω)]
    exact tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun i => (hMeas i).aemeasurable)
      (fun i => Eventually.of_forall (hVBound i)) (by simp [measure_ne_top])
      (Eventually.of_forall hVLim)
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn
    ((local_cap_waist_density_continuousOn P G lam hlam.le j).mono (Icc_subset_Ici_self : Icc 0 L₀ ⊆ Ici 0))).bddAbove
  have hWeights : ∀ᶠ m in atTop, ∀ᵐ L ∂ω,
      ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j+2) (L.val (Fin.last (j+2)))) ≤
        ENNReal.ofReal (B+1) := by
    filter_upwards [actual_fixed_cap_waist_density_uniform P G gs ns hs hg lam hlam hd j L₀ hL₀ 1 zero_lt_one]
      with m hm
    filter_upwards [hBox] with L hL
    apply ENNReal.ofReal_le_ofReal
    have hM := hB (mem_image_of_mem (localCapWaistDensity P G lam j) hL)
    have hClose := (abs_lt.mp (hm _ hL)).2
    linarith
  intro ε hε
  have hScale : Tendsto (fun i => ENNReal.ofReal (B+1) * ∫⁻ L, v i L ∂ω) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hVInt (a := ENNReal.ofReal (B+1)) (Or.inr ENNReal.ofReal_ne_top))
  filter_upwards [hScale.eventually (gt_mem_nhds hε)] with i hi
  filter_upwards [hWeights] with m hm
  apply lt_of_le_of_lt ?_ hi
  rw [← lintegral_const_mul' _ (v i) ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (hm.mono (fun L hL => mul_le_mul_of_nonneg_right hL zero_le))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
