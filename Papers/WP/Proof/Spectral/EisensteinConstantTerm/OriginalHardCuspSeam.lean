import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalHardCuspTruncation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergRadialForceModel
import Papers.WP.Proof.Spectral.EisensteinResidue.MeasurableCuspBandPairing

/-! The literal hard cutoff differs from the analytic smooth cutoff by a
measurable, bounded function on each actual finite physical cusp band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate Interval InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.EisensteinResidue

/-- The physical seam, with the single height endpoint assigned to the
hard cutoff's lower side. -/
def originalHardCuspSeam (s a b : ℂ) (T : ℝ) : ℝ→ℂ :=
  (Ioc T (T+1)).indicator (fun y =>
    (1-(Real.smoothTransition (y-T):ℂ))*maassSelbergHeightWaves s a b y)

private theorem log_height_wave_as_power (s : ℂ) {y : ℝ} (hy : 0<y) :
    complexLogHeightWave s y=(y:ℂ)^s := by
  rw [complexLogHeightWave,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ←Complex.ofReal_log hy.le,mul_comm]

theorem original_hard_cusp_seam_difference (s a b : ℂ) {T : ℝ} (hT : 0<T) (y : ℝ) :
    originalHardCuspSeam s a b T y =
      a*(originalHardCuspProfile s T y-incomingCuspRadialProfile s T y)+
      b*(originalHardCuspProfile (1-s) T y-incomingCuspRadialProfile (1-s) T y) := by
  by_cases hy : y∈Ioc T (T+1)
  · simp only [originalHardCuspSeam,indicator_of_mem hy,maassSelbergHeightWaves,
      log_height_wave_as_power _ (hT.trans hy.1),originalHardCuspProfile,if_pos hy.1,incomingCuspRadialProfile]
    ring
  · simp [originalHardCuspSeam,hy,original_hard_cusp_profile_sub_smooth_zero_outside _ hy]

theorem original_hard_cusp_seam_measurable (s a b : ℂ) (T : ℝ) :
    Measurable (originalHardCuspSeam s a b T) := by
  apply Measurable.indicator _ measurableSet_Ioc
  unfold maassSelbergHeightWaves complexLogHeightWave
  exact ((Complex.continuous_ofReal.measurable.comp
    (Real.smoothTransition.continuous.measurable.comp (measurable_id.sub measurable_const))).const_sub _).mul
      ((measurable_const.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log)))).add
      (measurable_const.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log)))))

theorem original_hard_cusp_seam_bounded (s a b : ℂ) {T : ℝ} (hT : 0<T) :
    ∃ M : ℝ, 0≤M ∧ ∀ y, ‖originalHardCuspSeam s a b T y‖≤M := by
  let m (y : ℝ) := (1-(Real.smoothTransition (y-T):ℂ))*maassSelbergHeightWaves s a b y
  have hW : ContinuousOn (maassSelbergHeightWaves s a b) (Ioi (0:ℝ)) :=
    fun y hy => ((maass_selberg_height_waves_derivative s a b hy).1.continuousAt).continuousWithinAt
  have hm : ContinuousOn m (Icc T (T+1)) := by
    apply ContinuousOn.mono _ (show Icc T (T+1)⊆Ioi (0:ℝ) from fun _ hy => hT.trans_le hy.1)
    exact (continuous_const.sub (Complex.continuous_ofReal.comp
      (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)))).continuousOn.mul hW
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
  refine ⟨max 0 M,le_max_left _ _,fun y => ?_⟩
  by_cases hy : y∈Ioc T (T+1)
  · rw [originalHardCuspSeam,indicator_of_mem hy]
    exact (hM y ⟨hy.1.le,hy.2⟩).trans (le_max_right _ _)
  · rw [originalHardCuspSeam,indicator_of_notMem hy,norm_zero]
    exact le_max_left _ _

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

/-- The exact quotient seam identity, with no change to the physical
surface or cusp labels. -/
theorem original_hard_cusp_wave_difference (i : Fin C.count) (s a b : ℂ)
    {T : ℝ} (hT : C.height i<T) (p : Q) :
    cuspProfile Γ C i (originalHardCuspSeam s a b T) p=
      a*(originalHardCuspWave Γ C i s T p-originalIncomingCuspWave Γ C i s T p)+
      b*(originalHardCuspWave Γ C i (1-s) T p-originalIncomingCuspWave Γ C i (1-s) T p) := by
  let S := range (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i))
  have hZ (y : ℝ) (hy : y≤T) : originalHardCuspSeam s a b T y=0 :=
    indicator_of_notMem (fun h : y∈Ioc T (T+1) => (not_lt_of_ge hy) h.1) _
  have hHard (z : ℂ) (y : ℝ) (hy : y≤T) : originalHardCuspProfile z T y=0 :=
    if_neg (not_lt.mpr hy)
  by_cases hp : p∈S
  · obtain ⟨q,rfl⟩ := hp
    let y : {y : ℝ // 0<y} := ⟨q.val.2,(C.height_pos i).trans q.property.2⟩
    change cuspProfile Γ C i _ (Cusps.horocyclePoint Γ (C.scaling i) q.val.1 y)=_
    unfold originalHardCuspWave originalIncomingCuspWave
    change cuspProfile Γ C i _ (Cusps.horocyclePoint Γ (C.scaling i) q.val.1 y)=
      a*(cuspProfile Γ C i _ (Cusps.horocyclePoint Γ (C.scaling i) q.val.1 y)-
        cuspProfile Γ C i _ (Cusps.horocyclePoint Γ (C.scaling i) q.val.1 y))+
      b*(cuspProfile Γ C i _ (Cusps.horocyclePoint Γ (C.scaling i) q.val.1 y)-
        cuspProfile Γ C i _ (Cusps.horocyclePoint Γ (C.scaling i) q.val.1 y))
    rw [cuspProfile_deep_horocycle Γ C i _ hT hZ _ _ q.property.2,
      cuspProfile_deep_horocycle Γ C i _ hT (hHard s) _ _ q.property.2,
      cuspProfile_deep_horocycle Γ C i _ hT (fun _ => incomingCuspRadialProfile_zero s) _ _ q.property.2,
      cuspProfile_deep_horocycle Γ C i _ hT (hHard (1-s)) _ _ q.property.2,
      cuspProfile_deep_horocycle Γ C i _ hT (fun _ => incomingCuspRadialProfile_zero (1-s)) _ _ q.property.2]
    exact original_hard_cusp_seam_difference s a b ((C.height_pos i).trans hT) y
  · unfold originalHardCuspWave originalIncomingCuspWave
    rw [cuspProfile_zero_of_outside_native_tail Γ C i _ hT hZ p hp,
      cuspProfile_zero_of_outside_native_tail Γ C i _ hT (hHard s) p hp,
      cuspProfile_zero_of_outside_native_tail Γ C i _ hT (fun _ => incomingCuspRadialProfile_zero s) p hp,
      cuspProfile_zero_of_outside_native_tail Γ C i _ hT (hHard (1-s)) p hp,
      cuspProfile_zero_of_outside_native_tail Γ C i _ hT (fun _ => incomingCuspRadialProfile_zero (1-s)) p hp]
    simp

/-- The literal actual seam is an L² vector. -/
theorem original_hard_cusp_seam_memLp [IsFiniteMeasure μ]
    (i : Fin C.count) (s a b : ℂ) {T : ℝ} (hT : C.height i<T) :
    MemLp (cuspProfile Γ C i (originalHardCuspSeam s a b T)) 2 μ := by
  obtain ⟨M,hM₀,hM⟩ := original_hard_cusp_seam_bounded s a b ((C.height_pos i).trans hT)
  exact original_cusp_profile_memLp_of_bound Γ C i _ (original_hard_cusp_seam_measurable s a b T)
    hT (fun _ hy => indicator_of_notMem (fun h => (not_lt_of_ge hy) h.1) _) hM₀ hM

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
