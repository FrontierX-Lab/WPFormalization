import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback
import Papers.WP.Proof.Spectral.OriginalWeakForm.PhysicalPlaneMeasure

/-! Restriction of a quotient L² class to an arbitrary frame's compact
unit band gives a continuous L¹ readout, without an injectivity requirement. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Cusps

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def rect : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2
private def ν := (volume : Measure Plane).restrict rect
private theorem rect_meas : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
private theorem rect_pos : rect ⊆ upperPlane := fun _ hp => zero_lt_one.trans_le hp.2.1

private def readBand (Γ : Subgroup SL(2, ℝ)) (M : SL(2, ℝ)) (p : Plane) :=
  OrbitSurface.projection Γ
    (M • (if hy : 0 < p.2 then upperPoint p.1 ⟨p.2, hy⟩ else UpperHalfPlane.I))

private theorem readBand_coord (Γ : Subgroup SL(2, ℝ)) (M : SL(2, ℝ)) (z : ℍ) :
    readBand Γ M (planeCoordinates z) = OrbitSurface.projection Γ (M • z) := by
  have he : upperPoint z.re ⟨z.im, z.im_pos⟩ = z := UpperHalfPlane.ext (Complex.re_add_im (z : ℂ))
  simp only [readBand, planeCoordinates, dite_eq_left z.im_pos, he]

private theorem band_ae (M : SL(2, ℝ)) {P : ActualPDE.Surface Γ → Prop}
    (hp : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, P x) : ∀ᵐ p ∂ν, P (readBand Γ M p) := by
  have hm : MeasurePreserving (fun z : ℍ => M • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ M) volume
  apply plane_restrict_ae_of_upperHalfPlane_ae rect_meas rect_pos
  filter_upwards [hm.quasiMeasurePreserving.ae (orbit_projection_ae Γ hp)] with z hz
  intro _
  rwa [show (z.re, z.im) = planeCoordinates z from rfl, readBand_coord]

private theorem band_integrable (M : SL(2, ℝ)) {f : ActualPDE.Surface Γ → ℂ}
    (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    Integrable (f ∘ readBand Γ M) ν := by
  let K := planeCoordinates ⁻¹' rect
  have hK : IsCompact K := by
    have hem : Topology.IsEmbedding planeCoordinates :=
      Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp UpperHalfPlane.isEmbedding_coe
    rw [hem.isCompact_iff, Set.image_preimage_eq_of_subset (range_planeCoordinates ▸ rect_pos)]
    exact isCompact_Icc.prod isCompact_Icc
  have hloc : LocallyIntegrable (f ∘ OrbitSurface.projection Γ) volume := by
    intro z
    obtain ⟨r, hr, _, h⟩ := OrbitSurface.exists_ball_projection_isometry_measurePreserving Γ z
    refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, ?_⟩
    have : IsFiniteMeasure ((volume : Measure ℍ).restrict (Metric.ball z r)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        measure_ball_lt_top (μ := (volume : Measure ℍ))⟩
    exact ((hf.mono_measure Measure.restrict_le_self).comp_measurePreserving h).integrable
      (by norm_num)
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul M
  have hm : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ M) volume
  have hloc' : LocallyIntegrable ((f ∘ OrbitSurface.projection Γ) ∘ e) volume := by
    apply (locallyIntegrable_map_homeomorph e).mp
    rwa [hm.map_eq]
  have hmp := (measurePreserving_planeCoordinates.restrict_preimage rect_meas).map_eq
  rw [Measure.restrict_restrict rect_meas, inter_eq_left.mpr rect_pos] at hmp
  rw [ν, ← hmp, measurableEmbedding_planeCoordinates.integrable_map_iff,
    restrict_withDensity (measurableEmbedding_planeCoordinates.measurable rect_meas)]
  rw [show (f ∘ readBand Γ M) ∘ planeCoordinates = (f ∘ OrbitSurface.projection Γ) ∘ e from
    funext fun z => congrArg f (readBand_coord Γ M z)]
  apply (integrable_withDensity_iff_integrable_smul
    (f := fun z : ℍ => (z.im ^ 2).toNNReal)
    (UpperHalfPlane.continuous_im.pow 2).measurable.real_toNNReal).mpr
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]
  exact (hloc'.integrableOn_isCompact hK).continuousOn_smul
    (UpperHalfPlane.continuous_im.pow 2).continuousOn hK

private theorem exists_band_restriction (M : SL(2, ℝ)) :
    ∃ U : ActualPDE.L2Space Γ →L[ℂ] Lp ℂ 1 ν,
      ∀ u, U u =ᵐ[ν] (u : ActualPDE.Surface Γ → ℂ) ∘ readBand Γ M := by
  let F (u : ActualPDE.L2Space Γ) := (band_integrable M (Lp.memLp u)).toL1 _
  have hF (u : ActualPDE.L2Space Γ) : F u =ᵐ[ν] (u : ActualPDE.Surface Γ → ℂ) ∘ readBand Γ M :=
    (band_integrable M (Lp.memLp u)).coeFn_toL1
  let U : ActualPDE.L2Space Γ →ₗ[ℂ] Lp ℂ 1 ν := {
    toFun := F
    map_add' := fun u v => Lp.ext (by
      filter_upwards [hF (u + v), hF u, hF v, Lp.coeFn_add (F u) (F v),
        band_ae M (Lp.coeFn_add u v)] with p huv hu hv he hp
      rw [huv, he, Pi.add_apply, hu, hv]
      exact hp)
    map_smul' := fun a u => Lp.ext (by
      filter_upwards [hF (a • u), hF u, Lp.coeFn_smul a (F u),
        band_ae M (Lp.coeFn_smul a u)] with p hau hu he hp
      change F (a • u) p = (a • F u) p
      rw [hau, he, Pi.smul_apply, hu]
      exact hp) }
  refine ⟨⟨U, ?_⟩, hF⟩
  apply U.continuous_of_seq_closed_graph
  intro u x y hx hy
  obtain ⟨i, hi, h⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have hsub : Tendsto (U ∘ u ∘ i) atTop (𝓝 y) := hy.comp hi.tendsto_atTop
  obtain ⟨k, hk, h'⟩ := (tendstoInMeasure_of_tendsto_Lp hsub).exists_seq_tendsto_ae
  apply Lp.ext
  filter_upwards [band_ae M h, h', hF x, ae_all_iff.mpr fun n => hF (u (i (k n)))]
    with p hp hy' hx' hu
  have hl : Tendsto (fun n => F (u (i (k n))) p) atTop (𝓝 (F x p)) := by
    rw [hx']
    exact (hp.comp hk.tendsto_atTop).congr fun n => (hu n).symm
  exact tendsto_nhds_unique hy' hl

/-- Read the flat integral on a fixed compact band, including when the
corresponding points of the quotient have several lifts in the band. -/
def cuspBand (C : CuspAtlas Γ) (j : Fin C.count) : ActualPDE.L2Space Γ →L[ℂ] ℂ :=
  (L1.integralCLM' (μ := ν) (E := ℂ) ℂ).comp
    (exists_band_restriction (Γ := Γ) (C.scaling j)).choose

theorem cuspBand_literal (C : CuspAtlas Γ) (j : Fin C.count)
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    cuspBand C j (hf.toLp f) =
      ∫ y in Icc (1 : ℝ) 2, ∫ x in Icc (0 : ℝ) 1, pullback C f j x y := by
  let U := (exists_band_restriction (Γ := Γ) (C.scaling j)).choose
  have hU : U (hf.toLp f) =ᵐ[ν] f ∘ readBand Γ (C.scaling j) :=
    ((exists_band_restriction (C.scaling j)).choose_spec (hf.toLp f)).trans
      (band_ae (C.scaling j) hf.coeFn_toLp)
  change L1.integralCLM' ℂ (U (hf.toLp f)) = _
  rw [← L1.integral_eq' ℂ, L1.integral_eq_integral, integral_congr_ae hU]
  have hi := band_integrable (C.scaling j) hf
  have hν : ν = (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (1 : ℝ) 2)) :=
    by rw [Measure.prod_restrict]; rfl
  rw [hν] at hi ⊢
  rw [integral_prod_symm _ hi]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hp : 0 < y := zero_lt_one.trans_le hy.1
  simp only [Function.comp_apply, readBand, pullback, horocyclePoint, dite_eq_left hp]

end WP.V5.Task2.CriticalMoving.Cusps
