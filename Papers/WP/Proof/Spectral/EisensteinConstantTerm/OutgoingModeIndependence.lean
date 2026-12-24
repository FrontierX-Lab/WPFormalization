import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightZeroMeanAtlas

/-! Each outgoing cutoff has its recorded coefficient in its own actual
width-one tail. The outgoing columns are independent modulo zero means. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology ContDiff BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar WP.V5.Stage1.DenseCuspZero

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- The angular mean of a sum of literal cutoff modes reads the coefficient
on the given native physical cusp at every sufficiently large height. -/
theorem original_cutoff_mode_sum_horocycle_integral
    (i : Fin C.count) (s : ℂ) (β : Fin C.count → ℂ)
    {T y : ℝ} (hT : ∀ j, C.height j<T) (hy : T+1≤y) (hy0 : 0<y) :
    (∫ t,Cusps.pullback C (∑ j, β j • originalIncomingCuspWave Γ C j s T) i t y
      ∂Cusps.horocycleMeasure) = β i*(y : ℂ)^s := by
  let v : {a : ℝ // 0<a} := ⟨y,hy0⟩
  unfold Cusps.horocycleMeasure
  rw [←restrict_Ico_eq_restrict_Icc]
  have hI : C.height i<y := (hT i).trans_le (by linarith)
  have hPoint (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      Cusps.pullback C (∑ j, β j • originalIncomingCuspWave Γ C j s T) i t y = β i*(y : ℂ)^s := by
    simp only [Cusps.pullback,dite_eq_left hy0,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hRead (j : Fin C.count) :
        originalIncomingCuspWave Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) t ⟨y,hy0⟩) =
          if i=j then (y : ℂ)^s else 0 :=
      original_incoming_cusp_wave_deep Γ C i j s (hT j) t ht v hI hy
    simp only [hRead]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  exact (setIntegral_congr_fun measurableSet_Ico hPoint).trans (by simp [integral_const])

/-- A sum of literal outgoing cusp profiles whose genuine sufficiently
high means vanish has every coefficient zero. -/
theorem original_cutoff_mode_sum_coefficients_zero_of_zero_means
    (s : ℂ) (β : Fin C.count → ℂ)
    {T Y : ℝ} (hT : ∀ j, C.height j<T) (hT_Y : T+1≤Y) (hY : 0<Y)
    (h : HasZeroTailMeans C Y⁻¹ (∑ j, β j • originalIncomingCuspWave Γ C j s T)) : β=0 := by
  funext i
  have hI : (volume : Measure ℝ).restrict (Ici Y) ≠ 0 := by
    intro hZero
    have hVol := congrArg (fun μ : Measure ℝ => μ (Icc Y (Y+1))) hZero
    rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr (fun y hy => hy.1),
      Real.volume_Icc,Measure.coe_zero,Pi.zero_apply] at hVol
    have hOne : Y+1-Y=1 := by ring
    rw [hOne,ENNReal.ofReal_one] at hVol
    exact one_ne_zero hVol
  letI : NeBot (ae ((volume : Measure ℝ).restrict (Ici Y))) := ae_neBot.mpr hI
  have hZero := h i
  rw [inv_inv] at hZero
  obtain ⟨y,hy,hz⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ici).and hZero).exists
  have hYy : 0<y := hY.trans_le hy
  rw [original_cutoff_mode_sum_horocycle_integral Γ C i s β hT (hT_Y.trans hy) hYy] at hz
  exact (mul_eq_zero.mp hz.2).resolve_right (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hYy.ne')))

#print axioms original_cutoff_mode_sum_coefficients_zero_of_zero_means

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
