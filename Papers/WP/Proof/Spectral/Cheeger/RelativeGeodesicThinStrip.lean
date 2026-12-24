import Papers.WP.Proof.Geometry.ActualRelativeCollar.AreaDensity

/-! A thin strip along either of the two boundary traces in M.1. The angular
trace is measured in a period-one Fermi coordinate, with the physical
waist length restored by the metric and volume calculations. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel WP.V5.Spectral.CollarInflation WP.V5.Spectral.RelativeCollar
open WP.V5.Stage1.FermiCollar Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

/-- Physical speed integrated over a measurable period-coordinate trace
on the parallel at radial coordinate `t`. -/
def fermiParallelTraceLength (ell t : ℝ) (S : Set ℝ) : ℝ :=
  ∫ θ in S, Real.sqrt (poincareTangentNormSq (fermiPoint t (ell * θ))
    (fermiVelocity t (ell * θ) 0 ell))

theorem fermiParallelTraceLength_eq (ell t : ℝ) (h : 0 ≤ ell) (S : Set ℝ) :
    fermiParallelTraceLength ell t S = ell * Real.cosh t * volume.real S := by
  have hVelocity (θ : ℝ) : poincareTangentNormSq (fermiPoint t (ell * θ))
      (fermiVelocity t (ell * θ) 0 ell) = (ell * Real.cosh t) ^ 2 := by
    simpa only [one_pow, mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      fermiVelocity_metric_period_one ell t θ 0 1
  unfold fermiParallelTraceLength
  simp_rw [hVelocity, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg h (Real.cosh_pos t).le)]
  simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
  ring

/-- Exact area of a Fermi strip with any measurable angular section. -/
theorem physicalFermiArea_strip (ell t : ℝ) (hell : 0 < ell) (ht : 0 ≤ t)
    (S : Set ℝ) (hS : MeasurableSet S) :
    physicalFermiArea ell (Icc 0 t ×ˢ S) = ENNReal.ofReal (ell * Real.sinh t) * volume S := by
  unfold physicalFermiArea
  rw [withDensity_apply _ (measurableSet_Icc.prod hS)]
  change (∫⁻ p in Icc 0 t ×ˢ S, ENNReal.ofReal (ell * Real.cosh p.1)
    ∂(volume.prod volume)) = _
  rw [setLIntegral_prod_symm _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  have hint : IntegrableOn (fun r : ℝ => ell * Real.cosh r) (Icc 0 t) :=
    (continuous_const.mul Real.continuous_cosh).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (fun r => mul_nonneg hell.le (Real.cosh_pos r).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => Real.hasDerivAt_sinh r)
      (Real.continuous_cosh.intervalIntegrable 0 t), Real.sinh_zero, sub_zero]

/-- An embedded strip has the computed area on the original quotient surface. -/
theorem actual_fermi_strip_area (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A : SL(2, ℝ))
    (ell t : ℝ) (hell : 0 < ell) (ht : 0 ≤ t) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : InjOn (actualFermiMap Γ A ell) (Icc 0 t ×ˢ S)) :
    OrbitSurface.area Γ (actualFermiMap Γ A ell '' (Icc 0 t ×ˢ S)) =
      ENNReal.ofReal (ell * Real.sinh t) * volume S := by
  have h := congrArg (fun μ : Measure (OrbitSurface Γ) => μ univ)
    (actual_fermi_piece_map_eq Γ A ell hell _ (measurableSet_Icc.prod hS) hinj)
  rw [Measure.map_apply (actual_fermi_map_continuous Γ A ell).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
  rw [← h, physicalFermiArea_strip ell t hell ht S hS]

/-- Choose one of the two original angular traces. The parallel length
tends to at most half the boundary length, and the physical thin strip
has area bounded by half the full radial strip area. -/
theorem shorter_fermi_trace (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A : SL(2, ℝ))
    (ell : ℝ) (hell : 0 < ell) (U : Set ℝ)
    (hU : MeasurableSet U) (hsub : U ⊆ Ico 0 1) :
    ∃ S : Set ℝ, (S = U ∨ S = Ico 0 1 \ U) ∧ MeasurableSet S ∧
      S ⊆ Ico 0 1 ∧ ell * volume.real S ≤ ell / 2 ∧
      Tendsto (fun t => fermiParallelTraceLength ell t S) (𝓝 0)
        (𝓝 (ell * volume.real S)) ∧
      ∀ t : ℝ, 0 ≤ t → InjOn (actualFermiMap Γ A ell) (Icc 0 t ×ˢ S) →
        OrbitSurface.area Γ (actualFermiMap Γ A ell '' (Icc 0 t ×ˢ S)) ≤
          ENNReal.ofReal (ell * Real.sinh t / 2) := by
  let I := Ico (0 : ℝ) 1
  have hI : (volume : Measure ℝ) I = 1 := by simp [I, Real.volume_Ico]
  have hcover : I \ U ∪ U = I := sdiff_union_of_subset hsub
  have hadd : (volume : Measure ℝ) (I \ U) + volume U = 1 := by
    rw [← measure_union disjoint_sdiff_left hU, hcover, hI]
  have hone : ∃ S : Set ℝ, (S = U ∨ S = I \ U) ∧ volume S ≤ ENNReal.ofReal (1 / 2) := by
    by_cases hs : volume U ≤ ENNReal.ofReal (1 / 2)
    · exact ⟨U, Or.inl rfl, hs⟩
    refine ⟨I \ U, Or.inr rfl, ?_⟩
    have hUle : volume U ≤ 1 := hI ▸ measure_mono hsub
    have hCle : volume (I \ U) ≤ 1 := hI ▸ measure_mono sdiff_subset
    have hReal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hCle)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hUle), ENNReal.toReal_one] at hReal
    have hu := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hUle)).mp (lt_of_not_ge hs)
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hCle)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨S, heq, hhalf⟩ := hone
  have hS : MeasurableSet S := heq.elim (· ▸ hU) (· ▸ measurableSet_Ico.diff hU)
  have hSI : S ⊆ I := heq.elim (· ▸ hsub) (· ▸ sdiff_subset)
  have hreal : volume.real S ≤ 1 / 2 := by
    simpa only [MeasureTheory.Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hhalf
  refine ⟨S, heq, hS, hSI, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hreal hell.le]
  · simp_rw [fermiParallelTraceLength_eq ell _ hell.le S]
    have hh : Continuous (fun t : ℝ => ell * Real.cosh t * volume.real S) := by fun_prop
    simpa only [ContinuousAt, Real.cosh_zero, mul_one] using hh.continuousAt (x := (0 : ℝ))
  · intro t ht hinj
    rw [actual_fermi_strip_area Γ A ell t hell ht S hS hinj]
    calc
      _ ≤ ENNReal.ofReal (ell * Real.sinh t) * ENNReal.ofReal (1 / 2) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hell.le (Real.sinh_nonneg_iff.mpr ht))]
        congr 1
        ring

end WP.Spectral.RelativeGeodesic
