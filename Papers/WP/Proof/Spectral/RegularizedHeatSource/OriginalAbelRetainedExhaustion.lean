import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelRetainedTruncation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightOneCutoffVanishing
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalPointSpectrumCounting
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelLocalSpectralDiagonal
import Mathlib.Analysis.Normed.Group.Tannery

/-! The exact retained original quotient tends to the full quotient,
with dominated convergence for the actual point-mode sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel
open WP.V5.AmbientSpectral
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "Q" => ActualPDE.Surface D
local notation "μ" => ActualPDE.surfaceArea D
local notation "π" => OrbitSurface.projection D

/-- Every actual point is retained at every sufficiently high original
physical truncation. -/
theorem original_labelled_retained_eventually_mem
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C.atlas E) (p : Q) :
    ∀ᶠ Y in atTop,p∈retainedSourceCuspLocus C Y := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective D p
  obtain ⟨T,hT,hNative,hCut⟩ := exists_native_cusp_cutoff_zero_above_lifted_compact
    D C.atlas hE (isCompact_singleton (x:=z))
  filter_upwards [eventually_ge_atTop (T+1)] with Y hY
  intro h
  obtain ⟨i,w,⟨v,hv,rfl⟩,hproj⟩ := mem_iUnion.mp h
  have hy : T+1<v.im := hY.trans_lt hv
  let y : {u : ℝ // 0<u} := ⟨v.im,v.im_pos⟩
  have hv' : Cusps.upperPoint v.re y=v := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [Cusps.upperPoint,y,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  have hCutoff := hCut T le_rfl i 2 z (mem_singleton z)
  rw [←hproj,←hv'] at hCutoff
  change cuspProfile D C.atlas i (incomingCuspRadialProfile 2 T)
      (Cusps.horocyclePoint D (C.atlas.scaling i) v.re y)=0 at hCutoff
  rw [cuspProfile_deep_horocycle D C.atlas i _ (hNative i)
    (fun _ => incomingCuspRadialProfile_zero 2) _ _ ((hNative i).trans ((lt_add_one T).trans hy)),
    incomingCuspRadialProfile_eq_power 2 hy.le] at hCutoff
  exact (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr v.im_pos.ne'))) hCutoff

/-- Integrating an integrable actual function on these physical retained
sets converges to its full original integral. -/
theorem original_labelled_retained_integral_limit
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C.atlas E)
    (f : Q→ℝ) (hF : Integrable f μ) :
    Tendsto (fun Y : ℝ => ∫ x in retainedSourceCuspLocus C Y,f x ∂μ)
      atTop (𝓝 (∫ x,f x ∂μ)) := by
  let K := retainedSourceCuspLocus C
  have hK (Y : ℝ) : MeasurableSet (K Y) :=
    (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have he : (fun Y => ∫ x in K Y,f x ∂μ)=(fun Y => ∫ x,(K Y).indicator f x ∂μ) :=
    funext fun Y => (integral_indicator (hK Y)).symm
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun x => ‖f x‖)
  · exact Eventually.of_forall fun Y => hF.aestronglyMeasurable.indicator (hK Y)
  · exact Eventually.of_forall fun Y => ae_of_all _ fun x => by
      by_cases hx : x∈K Y <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hx]
  · exact hF.norm
  · apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [original_labelled_retained_eventually_mem C E hE x] with Y hY
    exact (indicator_of_mem hY f).symm

/-- In the retained truncation, the positive point mode part converges to
the entire original point spectral measure. -/
theorem original_retained_point_sum_limit
    (hG : GraphSingleValued (closedDifferentialGraph D))
    [IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group)]
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C.atlas E)
    (q : ℝ→ℝ) (hq₀ : ∀ x,0≤q x)
    (hQ : Integrable q (pointSpectralMeasure (laplacian D hG))) :
    Tendsto (fun Y : ℝ => ∑' z : OriginalPointMode D hG, q z.1.val*
      ∫ p in retainedSourceCuspLocus C Y,‖originalPointModeFunction Γ C.lift hG z p‖^2 ∂μ)
      atTop (𝓝 (∫ x,q x ∂pointSpectralMeasure (laplacian D hG))) := by
  let P := originalPointModeFunction Γ C.lift hG
  have hI (z : OriginalPointMode D hG) : Integrable (fun p => ‖P z p‖^2) μ := by
    have h := ((exists_original_point_mode_representative D hG z).choose_spec.choose).2
    exact (memLp_two_iff_integrable_sq_norm (MemLp.aestronglyMeasurable h)).mp h
  have hNorm (z : OriginalPointMode D hG) : (∫ p,‖P z p‖^2 ∂μ)=1 := by
    let W := exists_original_point_mode_representative D hG z
    have h : MemLp.toLp W.choose W.choose_spec.choose.2=originalPointModeVector D hG z :=
      W.choose_spec.choose_spec.2
    change (∫ p,‖W.choose p‖^2 ∂μ)=1
    rw [←complexLp_norm_sq_eq_integral W.choose_spec.choose.2,h]
    rw [show ‖originalPointModeVector D hG z‖=1 from
      (originalPointEnergyBasis D hG z.1).orthonormal.norm_eq_one z.2,one_pow]
  let w (z : OriginalPointMode D hG) := q z.1.val
  have hSum : Summable w := original_point_modes_summable D hG q hq₀ hQ
  have hBound : ∀ᶠ Y : ℝ in atTop, ∀ z : OriginalPointMode D hG,
      ‖w z*(∫ p in retainedSourceCuspLocus C Y,‖P z p‖^2 ∂μ)‖ ≤ w z := by
    exact Eventually.of_forall fun Y z => by
      let K := retainedSourceCuspLocus C Y
      have h0 : 0≤∫ p in K,‖P z p‖^2 ∂μ := integral_nonneg fun p => sq_nonneg _
      have h1 : (∫ p in K,‖P z p‖^2 ∂μ)≤1 :=
        (setIntegral_le_integral (hI z) (ae_of_all _ fun p => sq_nonneg _)).trans_eq (hNorm z)
      rw [Real.norm_of_nonneg (mul_nonneg (hq₀ _) h0)]
      exact mul_le_of_le_one_right (hq₀ _) h1
  have hL (z : OriginalPointMode D hG) :
      Tendsto (fun Y : ℝ => w z*∫ p in retainedSourceCuspLocus C Y,‖P z p‖^2 ∂μ) atTop (𝓝 (w z)) := by
    simpa only [hNorm z,mul_one] using
      (original_labelled_retained_integral_limit C E hE _ (hI z)).const_mul (w z)
  rw [original_point_modes_integral D hG q hQ]
  exact tendsto_tsum_of_dominated_convergence hSum hL hBound

end WP.V5.Stage1.RegularizedHeat
