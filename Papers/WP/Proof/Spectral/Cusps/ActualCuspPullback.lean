import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.AreaNullTransport

/-! Normalized cusp Fourier averages on the actual quotient are well-defined
on L² classes at every positive height. Compact coordinate bands below the
embedded tail need only local sheets of the quotient projection. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Cusps

open Filter MeasureTheory Set
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem upperPoint_re_im (z : ℍ) : upperPoint z.re ⟨z.im, z.im_pos⟩ = z := by
  apply UpperHalfPlane.ext
  exact Complex.re_add_im (z : ℂ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem pullback_from_frame (C : CuspAtlas Γ) (f : ActualPDE.Surface Γ → ℂ)
    (j : Fin C.count) (z : ℍ) :
    pullback C f j z.re z.im = f (OrbitSurface.projection Γ (C.scaling j • z)) := by
  simp only [pullback, dite_eq_left z.im_pos, horocyclePoint, upperPoint_re_im]

/-- The original period-one coordinate pullbacks are independent of the L²
representative, on the whole positive half-cylinder. -/
theorem actual_cusp_pullback_congr_ae (C : CuspAtlas Γ)
    {f g : ActualPDE.Surface Γ → ℂ} (he : f =ᵐ[ActualPDE.surfaceArea Γ] g)
    (j : Fin C.count) :
    (fun p : Plane => pullback C f j p.1 p.2) =ᵐ[horocycleMeasure.prod heightMeasure]
      (fun p : Plane => pullback C g j p.1 p.2) := by
  have hframe : MeasurePreserving (fun z : ℍ => C.scaling j • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (C.scaling j)) volume
  have hu := hframe.quasiMeasurePreserving.ae (orbit_projection_ae Γ he)
  have hp : ∀ᵐ p : Plane ∂volume.restrict upperPlane,
      pullback C f j p.1 p.2 = pullback C g j p.1 p.2 := by
    apply plane_ae_of_upperHalfPlane_ae
    filter_upwards [hu] with z hz
    simpa only [pullback_from_frame] using hz
  rw [horocycleMeasure, heightMeasure, Measure.prod_restrict]
  exact hp.filter_mono (ae_mono (Measure.restrict_mono_set _ (fun _ hp => hp.2)))

private theorem quotient_pullback_locallyIntegrable {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    LocallyIntegrable (f ∘ OrbitSurface.projection Γ) (volume : Measure ℍ) := by
  intro z
  obtain ⟨r, hr, _, hP⟩ := OrbitSurface.exists_ball_projection_isometry_measurePreserving Γ z
  refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, ?_⟩
  have : IsFiniteMeasure ((volume : Measure ℍ).restrict (Metric.ball z r)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top (μ := (volume : Measure ℍ))⟩
  exact ((hf.mono_measure Measure.restrict_le_self).comp_measurePreserving hP).integrable (by norm_num)

private theorem framed_pullback_locallyIntegrable (P : SL(2, ℝ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    LocallyIntegrable (fun z : ℍ => f (OrbitSurface.projection Γ (P • z))) volume := by
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
  have hP : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  change LocallyIntegrable ((f ∘ OrbitSurface.projection Γ) ∘ e) (volume : Measure ℍ)
  apply (locallyIntegrable_map_homeomorph e).mp
  rw [hP.map_eq]
  exact quotient_pullback_locallyIntegrable hf

private theorem flat_area_eq_hyperbolic_withDensity :
    (volume : Measure ℂ).comap UpperHalfPlane.coe =
      (volume : Measure ℍ).withDensity (fun z : ℍ => (↑(NNReal.mk z.im z.im_pos.le ^ 2) : ℝ≥0∞)) := by
  let Y (z : ℍ) : ℝ≥0 := ⟨z.im, z.im_pos.le⟩
  have hY : Measurable Y := UpperHalfPlane.continuous_im.subtype_mk (fun z => z.im_pos.le) |>.measurable
  let Yinv (z : ℍ) : ℝ≥0 := (1 / Y z) ^ 2
  have hYInv : Measurable (fun z : ℍ => (Yinv z : ℝ≥0∞)) := by
    exact ((measurable_const.div hY).pow_const 2).coe_nnreal_ennreal
  have hYP : Measurable (fun z : ℍ => (↑(Y z ^ 2) : ℝ≥0∞)) :=
    (hY.pow_const 2).coe_nnreal_ennreal
  let flat := (volume : Measure ℂ).comap UpperHalfPlane.coe
  change flat = (flat.withDensity (fun z => (Yinv z : ℝ≥0∞))).withDensity (fun z => ↑(Y z ^ 2))
  rw [← withDensity_mul _ hYInv hYP]
  have hprod : (fun z : ℍ => (Yinv z : ℝ≥0∞)) *
      (fun z : ℍ => (↑(Y z ^ 2) : ℝ≥0∞)) = 1 := by
    funext z
    rw [Pi.mul_apply, Pi.one_apply, ← ENNReal.coe_mul]
    dsimp only [Yinv]
    rw [← mul_pow]
    simp [show Y z ≠ 0 from NNReal.ne_iff.mp z.im_ne_zero]
  rw [hprod, withDensity_one]

private theorem flat_area_map_coordinates :
    ((volume : Measure ℂ).comap UpperHalfPlane.coe).map (fun z : ℍ => (z.re, z.im)) =
      (volume : Measure Plane).restrict upperPlane := by
  change ((volume : Measure ℂ).comap UpperHalfPlane.coe).map
    (Complex.equivRealProdCLM ∘ UpperHalfPlane.coe) = _
  rw [← Measure.map_map Complex.equivRealProdCLM.continuous.measurable UpperHalfPlane.measurable_coe]
  rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]
  have hrange : range UpperHalfPlane.coe = Complex.equivRealProdCLM ⁻¹' upperPlane := by
    ext z
    simp [UpperHalfPlane.range_coe, upperPlane]
  have hupper : MeasurableSet upperPlane := (isOpen_lt continuous_const continuous_snd).measurableSet
  rw [hrange, ← Measure.restrict_map Complex.equivRealProdCLM.continuous.measurable hupper]
  exact congrArg (fun μ : Measure Plane => μ.restrict upperPlane)
    Complex.volume_preserving_equiv_real_prod.map_eq

private theorem integrable_cusp_pullback_band (C : CuspAtlas Γ)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) (j : Fin C.count)
    {a b : ℝ} (ha : 0 < a) :
    Integrable (fun p : Plane => pullback C f j p.1 p.2)
      (horocycleMeasure.prod ((volume : Measure ℝ).restrict (Icc a b))) := by
  let S : Set Plane := Icc 0 1 ×ˢ Icc a b
  let coord (z : ℍ) : Plane := (z.re, z.im)
  let X := coord ⁻¹' S
  let flat := (volume : Measure ℂ).comap UpperHalfPlane.coe
  let F (z : ℍ) := f (OrbitSurface.projection Γ (C.scaling j • z))
  let Y (z : ℍ) : ℝ≥0 := ⟨z.im, z.im_pos.le⟩
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hcoords : Topology.IsEmbedding coord :=
    Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp UpperHalfPlane.isEmbedding_coe
  have hcoordM : MeasurableEmbedding coord :=
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe
  have hX : MeasurableSet X := hcoordM.measurable hS
  have hsub : S ⊆ upperPlane := fun _ h => ha.trans_le h.2.1
  have hImg : coord '' X = S := by
    apply image_preimage_eq_of_subset
    intro p hp
    exact ⟨⟨⟨p.1, p.2⟩, hsub hp⟩, rfl⟩
  have hK : IsCompact X := by
    rw [hcoords.isCompact_iff, hImg]
    exact isCompact_Icc.prod isCompact_Icc
  have hF : IntegrableOn F X volume :=
    (framed_pullback_locallyIntegrable (C.scaling j) hf).integrableOn_isCompact hK
  have hY : Continuous Y := UpperHalfPlane.continuous_im.subtype_mk (fun z => z.im_pos.le)
  have hint : IntegrableOn F X flat := by
    change Integrable F (flat.restrict X)
    rw [show flat = (volume : Measure ℍ).withDensity (fun z => ↑(Y z ^ 2)) from
      flat_area_eq_hyperbolic_withDensity, restrict_withDensity hX]
    apply (integrable_withDensity_iff_integrable_smul
      (f := fun z : ℍ => Y z ^ 2) (hY.measurable.pow_const 2)).mpr
    exact hF.continuousOn_smul (UpperHalfPlane.continuous_im.pow 2).continuousOn hK
  have hmap : (flat.restrict X).map coord = (volume : Measure Plane).restrict S := by
    rw [← hcoordM.restrict_map, flat_area_map_coordinates,
      Measure.restrict_restrict hS, inter_eq_left.mpr hsub]
  rw [horocycleMeasure, Measure.prod_restrict]
  change Integrable _ ((volume : Measure Plane).restrict S)
  rw [← hmap, hcoordM.integrable_map_iff]
  have hE : (fun p : Plane => pullback C f j p.1 p.2) ∘ coord = F :=
    funext fun z => pullback_from_frame C f j z
  rwa [hE]

private theorem positive_height_band_cover :
    (⋃ k : ℕ, Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)) = Ioi (0 : ℝ) := by
  ext y
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    exact (by positivity : 0 < 1 / ((k : ℝ) + 1)).trans_le hk.1
  · intro hy
    obtain ⟨k, hk⟩ := exists_nat_ge (max y y⁻¹)
    have hy₀ : 0 < y := hy
    have hi : y⁻¹ ≤ (k : ℝ) + 1 := (le_max_right _ _).trans (hk.trans (le_add_of_nonneg_right zero_le_one))
    refine mem_iUnion.mpr ⟨k, ?_, (le_max_left _ _).trans (hk.trans (le_add_of_nonneg_right zero_le_one))⟩
    rw [one_div]
    exact inv_le_comm₀ (by positivity) hy₀ |>.mpr hi

/-- Local sheet integrability on compact bands gives the original Fubini
condition on every positive height, including below the embedded tail. -/
theorem actual_cusp_hasRegularPullback (C : CuspAtlas Γ)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    HasRegularPullback C f := by
  intro j
  let B (k : ℕ) := Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)
  have hcover : (⋃ k, B k) = Ioi (0 : ℝ) := positive_height_band_cover
  have hi (k : ℕ) : Integrable (fun p : Plane => pullback C f j p.1 p.2)
      (horocycleMeasure.prod ((volume : Measure ℝ).restrict (B k))) :=
    integrable_cusp_pullback_band C hf j (by positivity)
  constructor
  · rw [horocycleMeasure, heightMeasure, Measure.prod_restrict, ← hcover, prod_iUnion,
      aestronglyMeasurable_iUnion_iff]
    intro k
    have h := (hi k).aestronglyMeasurable
    rwa [horocycleMeasure, Measure.prod_restrict] at h
  · rw [heightMeasure, ← hcover, ae_restrict_iUnion_iff]
    have : SFinite horocycleMeasure := by unfold horocycleMeasure; infer_instance
    exact fun k => (hi k).prod_left_ae

/-- The two Fubini and representative fields of the exact source spectral
split are verified on the original normalized cusp coordinates. -/
theorem actual_cusp_fubini_representatives (C : CuspAtlas Γ) : FubiniRepresentativeTarget C := by
  refine ⟨fun f hf => actual_cusp_hasRegularPullback C hf, ?_⟩
  intro f g hf hg hfg j
  exact actual_cusp_pullback_congr_ae C ((hf.toLp_eq_toLp_iff hg).mp hfg) j

private def cuspBandMeasure (a b : ℝ) : Measure Plane :=
  horocycleMeasure.prod ((volume : Measure ℝ).restrict (Icc a b))

private theorem cuspBandMeasure_le {a b : ℝ} (ha : 0 < a) :
    cuspBandMeasure a b ≤ horocycleMeasure.prod heightMeasure := by
  unfold cuspBandMeasure heightMeasure
  rw [horocycleMeasure, Measure.prod_restrict, Measure.prod_restrict]
  exact Measure.restrict_mono_set _ (Set.prod_mono Subset.rfl (fun _ h => ha.trans_le h.1))

private theorem cuspBandMeasure_ae_positive {a b : ℝ} (ha : 0 < a) :
    ∀ᵐ p : Plane ∂cuspBandMeasure a b, 0 < p.2 := by
  unfold cuspBandMeasure horocycleMeasure
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono
    (fun _ h => ha.trans_le h.2.1)

private theorem actual_cuspBand_ae (C : CuspAtlas Γ) (j : Fin C.count)
    {a b : ℝ} (ha : 0 < a) {P : ActualPDE.Surface Γ → Prop}
    (hP : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, P x) :
    ∀ᵐ p : Plane ∂cuspBandMeasure a b, ∀ hp : 0 < p.2,
      P (horocyclePoint Γ (C.scaling j) p.1 ⟨p.2, hp⟩) := by
  classical
  let f (x : ActualPDE.Surface Γ) : ℂ := if P x then 0 else 1
  have he : f =ᵐ[ActualPDE.surfaceArea Γ] (0 : ActualPDE.Surface Γ → ℂ) := by
    filter_upwards [hP] with x hx
    simp [f, hx]
  filter_upwards [(actual_cusp_pullback_congr_ae C he j).filter_mono
    (ae_mono (cuspBandMeasure_le (b := b) ha))] with p h
  intro hp
  by_contra hn
  simp [pullback, hp, f, hn] at h

private def bandPullback (C : CuspAtlas Γ) (j : Fin C.count)
    {a b : ℝ} (ha : 0 < a) : ActualPDE.L2Space Γ →ₗ[ℂ] Lp ℂ 1 (cuspBandMeasure a b) := by
  let h (u : ActualPDE.L2Space Γ) : MemLp (fun p : Plane => pullback C u j p.1 p.2) 1
      (cuspBandMeasure a b) := memLp_one_iff_integrable.mpr
    (integrable_cusp_pullback_band (b := b) C (Lp.memLp u) j ha)
  let F (u : ActualPDE.L2Space Γ) := (h u).toLp (fun p : Plane => pullback C u j p.1 p.2)
  have hF (u : ActualPDE.L2Space Γ) :
      (F u : Plane → ℂ) =ᵐ[cuspBandMeasure a b] fun p => pullback C u j p.1 p.2 :=
    MemLp.coeFn_toLp (h u)
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    apply Lp.ext
    filter_upwards [hF (u + v), hF u, hF v, Lp.coeFn_add (F u) (F v),
      actual_cuspBand_ae C j ha (Lp.coeFn_add u v)] with p hsum hu hv hadd h
    rw [hsum, hadd, Pi.add_apply, hu, hv]
    by_cases hp : 0 < p.2
    · simpa [pullback, hp] using h hp
    · simp [pullback, hp]
  · intro r u
    apply Lp.ext
    filter_upwards [hF (r • u), hF u, Lp.coeFn_smul r (F u),
      actual_cuspBand_ae C j ha (Lp.coeFn_smul r u)] with p hmul hu hsmul h
    change (F (r • u)) p = (r • F u) p
    rw [hmul, hsmul, Pi.smul_apply, hu]
    by_cases hp : 0 < p.2
    · simpa [pullback, hp] using h hp
    · simp [pullback, hp]

private theorem bandPullback_ae (C : CuspAtlas Γ) (j : Fin C.count)
    {a b : ℝ} (ha : 0 < a) (u : ActualPDE.L2Space Γ) :
    (bandPullback C j (b := b) ha u : Plane → ℂ) =ᵐ[cuspBandMeasure a b]
      fun p => pullback C u j p.1 p.2 :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
    (integrable_cusp_pullback_band (b := b) C (Lp.memLp u) j ha))

/-- The actual restriction to a compact band is continuous on L² classes,
even for bands below the embedded cusp tail. -/
private theorem bandPullback_continuous (C : CuspAtlas Γ) (j : Fin C.count)
    {a b : ℝ} (ha : 0 < a) : Continuous (bandPullback C j (b := b) ha) := by
  let T := bandPullback C j (b := b) ha
  apply T.continuous_of_seq_closed_graph
  intro u x y hx hy
  obtain ⟨i, hi, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have hsub : Tendsto (T ∘ u ∘ i) atTop (𝓝 y) := (hy.comp hi.tendsto_atTop)
  obtain ⟨k, hk, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hsub).exists_seq_tendsto_ae
  apply Lp.ext
  filter_upwards [actual_cuspBand_ae C j ha hseq, ht, bandPullback_ae C j ha x,
    ae_all_iff.mpr (fun n => bandPullback_ae C j (a := a) (b := b) ha (u (i (k n)))),
    cuspBandMeasure_ae_positive (b := b) ha] with p hv hw hxPoint huPoint hp
  have hlim := (hv hp).comp (show Tendsto k atTop atTop from
    hk.tendsto_atTop)
  change Tendsto (fun n => (u (i (k n))) (horocyclePoint Γ (C.scaling j) p.1 ⟨p.2, hp⟩)) atTop
    (𝓝 (x (horocyclePoint Γ (C.scaling j) p.1 ⟨p.2, hp⟩))) at hlim
  have hlim' : Tendsto (fun n => T (u (i (k n))) p) atTop (𝓝 ((T x) p)) := by
    rw [hxPoint, pullback, dite_eq_left hp]
    apply hlim.congr
    intro n
    rw [huPoint n, pullback, dite_eq_left hp]
  exact tendsto_nhds_unique hw hlim'

private theorem periodIntegral_congr_ae {ν : Measure ℝ} [SFinite ν]
    {f g : Plane → ℂ} (h : f =ᵐ[horocycleMeasure.prod ν] g) :
    (fun y => ∫ x, f (x,y) ∂horocycleMeasure) =ᵐ[ν]
      (fun y => ∫ x, g (x,y) ∂horocycleMeasure) := by
  have : SFinite horocycleMeasure := by unfold horocycleMeasure; infer_instance
  have h' := (Measure.measurePreserving_swap (μ := ν) (ν := horocycleMeasure)).quasiMeasurePreserving.ae h
  exact (Measure.ae_ae_of_ae_prod h').mono fun y hy => integral_congr_ae hy

private def periodAverage (ν : Measure ℝ) [SFinite ν] :
    Lp ℂ 1 (horocycleMeasure.prod ν) →L[ℂ] Lp ℂ 1 ν := by
  have : SFinite horocycleMeasure := by unfold horocycleMeasure; infer_instance
  let h (f : Lp ℂ 1 (horocycleMeasure.prod ν)) := memLp_one_iff_integrable.mp (Lp.memLp f)
  let avg (f : Lp ℂ 1 (horocycleMeasure.prod ν)) (y : ℝ) := ∫ x, f (x,y) ∂horocycleMeasure
  let k (f : Lp ℂ 1 (horocycleMeasure.prod ν)) := (h f).integral_prod_right
  let F (f : Lp ℂ 1 (horocycleMeasure.prod ν)) := (k f).toL1 (avg f)
  have hF (f : Lp ℂ 1 (horocycleMeasure.prod ν)) : (F f : ℝ → ℂ) =ᵐ[ν] avg f :=
    (k f).coeFn_toL1
  let T : Lp ℂ 1 (horocycleMeasure.prod ν) →ₗ[ℂ] Lp ℂ 1 ν :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hF (f + g), hF f, hF g, Lp.coeFn_add (F f) (F g),
          (h f).prod_left_ae, (h g).prod_left_ae, periodIntegral_congr_ae (Lp.coeFn_add f g)]
          with y hsum hf hg hadd hfInt hgInt hlinear
        rw [hsum, hadd, Pi.add_apply, hf, hg]
        change avg (f + g) y = avg f y + avg g y
        rw [show avg (f + g) y = ∫ x, f (x,y) + g (x,y) ∂horocycleMeasure from hlinear]
        exact integral_add hfInt hgInt
      map_smul' := by
        intro r f
        apply Lp.ext
        filter_upwards [hF (r • f), hF f, Lp.coeFn_smul r (F f),
          periodIntegral_congr_ae (Lp.coeFn_smul r f)] with y hmul hf hsmul hlinear
        change (F (r • f)) y = (r • F f) y
        rw [hmul, hsmul, Pi.smul_apply, hf]
        change avg (r • f) y = r • avg f y
        rw [show avg (r • f) y = ∫ x, r • f (x,y) ∂horocycleMeasure from hlinear]
        exact integral_smul r _ }
  refine T.mkContinuous 1 fun f => ?_
  rw [one_mul]
  change ‖(k f).toL1 (avg f)‖ ≤ ‖f‖
  rw [L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm,
    integral_prod_symm _ (h f).norm]
  exact integral_mono (k f).norm (h f).integral_norm_prod_right
    (fun _ => norm_integral_le_integral_norm _)

private theorem periodAverage_ae {ν : Measure ℝ} [SFinite ν]
    (f : Lp ℂ 1 (horocycleMeasure.prod ν)) :
    (periodAverage ν f : ℝ → ℂ) =ᵐ[ν] fun y => ∫ x, f (x,y) ∂horocycleMeasure := by
  have : SFinite horocycleMeasure := by unfold horocycleMeasure; infer_instance
  exact (memLp_one_iff_integrable.mp (Lp.memLp f)).integral_prod_right.coeFn_toL1

private def periodBandOperator (C : CuspAtlas Γ) (j : Fin C.count)
    {a b : ℝ} (ha : 0 < a) : ActualPDE.L2Space Γ →L[ℂ] Lp ℂ 1 (volume.restrict (Icc a b)) :=
  (periodAverage _).comp ⟨bandPullback C j ha, bandPullback_continuous C j ha⟩

private theorem periodBandOperator_ae (C : CuspAtlas Γ) (j : Fin C.count)
    {a b : ℝ} (ha : 0 < a) (u : ActualPDE.L2Space Γ) :
    (periodBandOperator C j (b := b) ha u : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun y => ∫ x, pullback C u j x y ∂horocycleMeasure :=
  (periodAverage_ae _).trans (periodIntegral_congr_ae (bandPullback_ae C j ha u))

/-- The actual cusp classes form a closed subspace. Closure in the current
cuspidal-space definition therefore adds no noncuspidal L² class. -/
theorem actual_cuspClosureIdentification (C : CuspAtlas Γ) : CuspClosureIdentificationTarget C := by
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let b (k : ℕ) : ℝ := (k : ℝ) + 1
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  let T (j : Fin C.count) (k : ℕ) := periodBandOperator C j (b := b k) (ha k)
  let S := ⨅ j, ⨅ k, (T j k).toLinearMap.ker
  have hS : (S : Set (ActualPDE.L2Space Γ)) = cuspClasses C := by
    ext u
    change u ∈ S ↔ u ∈ cuspClasses C
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro h
      refine ⟨u, Lp.memLp u, Lp.toLp_coeFn _ _, actual_cusp_hasRegularPullback C (Lp.memLp u), ?_⟩
      intro j
      rw [heightMeasure, ← positive_height_band_cover, ae_restrict_iUnion_iff]
      intro k
      have hh := periodBandOperator_ae C j (b := b k) (ha k) u
      rw [show periodBandOperator C j (b := b k) (ha k) u = 0 from h j k] at hh
      exact hh.symm.trans (Lp.coeFn_zero _ _ _)
    · rintro ⟨f, hf, hr, _, hmean⟩ j k
      have hre : f =ᵐ[ActualPDE.surfaceArea Γ] u := hr ▸ (MemLp.coeFn_toLp hf).symm
      have hep := (actual_cusp_pullback_congr_ae C hre j).filter_mono
        (ae_mono (cuspBandMeasure_le (b := b k) (ha k)))
      have hbmono : (volume : Measure ℝ).restrict (Icc (a k) (b k)) ≤ heightMeasure :=
        Measure.restrict_mono_set _ (show Icc (a k) (b k) ⊆ Ioi (0 : ℝ) from
          fun _ hy => (ha k).trans_le hy.1)
      have hme := (hmean j).filter_mono (ae_mono hbmono)
      apply Lp.ext
      filter_upwards [periodBandOperator_ae C j (b := b k) (ha k) u,
        periodIntegral_congr_ae hep, hme, Lp.coeFn_zero ℂ 1 (volume.restrict (Icc (a k) (b k)))]
        with y hu he hm hz
      exact hu.trans (he.symm.trans (hm.trans hz.symm))
  have hclosed : IsClosed (S : Set (ActualPDE.L2Space Γ)) := by
    simp only [S, Submodule.coe_iInf]
    refine isClosed_iInter fun j => isClosed_iInter fun k => ?_
    change IsClosed ((T j k) ⁻¹' {0})
    exact isClosed_singleton.preimage (T j k).continuous
  unfold CuspClosureIdentificationTarget cuspidalSubspace
  rw [← hS, Submodule.span_eq]
  exact hclosed.closure_eq

/-- Every representative of a cuspidal L² class has zero period means
on every positive height band, with the genuine Fubini conditions. -/
theorem actual_cuspidalSubspace_mem_iff_zeroConstantTerms (C : CuspAtlas Γ)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    hf.toLp f ∈ cuspidalSubspace C ↔ HasZeroConstantTerms C f := by
  change hf.toLp f ∈ ((cuspidalSubspace C : Submodule ℂ (ActualPDE.L2Space Γ)) : Set _) ↔ _
  rw [show (cuspidalSubspace C : Set (ActualPDE.L2Space Γ)) = cuspClasses C from
    actual_cuspClosureIdentification C]
  constructor
  · rintro ⟨g, hg, hgf, hzero⟩
    have : SFinite heightMeasure := by unfold heightMeasure; infer_instance
    refine ⟨actual_cusp_hasRegularPullback C hf, fun j => ?_⟩
    have hrep := actual_cusp_pullback_congr_ae C ((hg.toLp_eq_toLp_iff hf).mp hgf) j
    exact (periodIntegral_congr_ae hrep).symm.trans (hzero.2 j)
  · exact fun h => ⟨f, hf, rfl, h⟩

open PartialSpectral WP.V5.Stage1.CriticalMatching

/-- Below the continuous threshold the decomposition of each actual
complex eigenspace implies the full additive counting identity. Mixed
residual and cuspidal eigenspaces retain both finite multiplicities. -/
theorem actual_lowEnergyMeasure_split_of_eigenspaces (C : CuspAtlas Γ)
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hsplit : ∀ lam ∈ Ico (0 : ℝ) (1/4), eigenspace (ActualOperator.laplacian Γ hG) lam =
      cuspidalEigenspace C hG lam ⊔ residualEigenspace C hG lam) :
    ActualOperator.lowEnergyMeasure Γ hG = residualLowMeasure C hG + cuspidalLowMeasure C hG := by
  unfold ActualOperator.lowEnergyMeasure residualLowMeasure cuspidalLowMeasure
  rw [Measure.sum_add_sum]
  apply congrArg Measure.sum
  funext lam
  by_cases hpos : 0 < lam.val
  · simp only [ite_eq_left hpos]
    let E := eigenspace (ActualOperator.laplacian Γ hG) lam.val
    let R := residualEigenspace C hG lam.val
    let U := cuspidalEigenspace C hG lam.val
    have hR : R = E ⊓ (cuspidalSubspace C)ᗮ := by
      exact ite_eq_left lam.property
    have hU : U = E ⊓ cuspidalSubspace C := rfl
    have hRle : R ≤ E := by rw [hR]; exact inf_le_left
    have hUle : U ≤ E := by rw [hU]; exact inf_le_left
    have : FiniteDimensional ℂ E := ActualOperator.finite_area_eigenspaces Γ hG lam.val
    have : FiniteDimensional ℂ R := Submodule.finiteDimensional_of_le hRle
    have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUle
    have hOrth : R ⊓ U = ⊥ := by
      rw [hR, hU]
      apply le_antisymm _ bot_le
      intro u hu
      rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hu.1.2 u hu.2.2)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq R U
    rw [hOrth, finrank_bot, add_zero, sup_comm, ← hsplit lam.val lam.property] at hsum
    change extendedDimension E • Measure.dirac lam =
      extendedDimension R • Measure.dirac lam + extendedDimension U • Measure.dirac lam
    rw [extendedDimension_eq_finrank, extendedDimension_eq_finrank, extendedDimension_eq_finrank,
      ← add_smul, ← Nat.cast_add, hsum]
  · simp [hpos]

/-- On the literal surface it suffices to supply the closed cusp-class
identification and the reducing-eigenspace theorem. The coordinate
Fubini and measure-addition components are proved consequences. -/
theorem actual_spectralSplit_of_closure_and_eigenspaces (C : CuspAtlas Γ)
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hclosure : CuspClosureIdentificationTarget C)
    (hsplit : ∀ lam ∈ Ico (0 : ℝ) (1/4), eigenspace (ActualOperator.laplacian Γ hG) lam =
      cuspidalEigenspace C hG lam ⊔ residualEigenspace C hG lam) :
    SpectralSplitIdentificationTarget C hG :=
  ⟨actual_cusp_fubini_representatives C, hclosure, hsplit,
    actual_lowEnergyMeasure_split_of_eigenspaces C hG hsplit⟩

/-- The actual low eigenspace decomposition supplies the complete cusp
split certificate after the analytic and counting parts proved above. -/
theorem actual_spectralSplit_of_eigenspaces (C : CuspAtlas Γ)
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hsplit : ∀ lam ∈ Ico (0 : ℝ) (1/4), eigenspace (ActualOperator.laplacian Γ hG) lam =
      cuspidalEigenspace C hG lam ⊔ residualEigenspace C hG lam) :
    SpectralSplitIdentificationTarget C hG :=
  actual_spectralSplit_of_closure_and_eigenspaces C hG (actual_cuspClosureIdentification C) hsplit

end WP.V5.Task2.CriticalMoving.Cusps
