import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.PeriodicCylinderSmoothing
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderRadialCompression

/-! Strong local L² convergence on the actual open strip follows from the original period cell. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped ENNReal Topology BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem strip_measure_le_of_bounded_angle {lo hi : ℝ} {K : Set Plane}
    (hK : Bornology.IsBounded (Prod.snd '' K))
    (hsub : K ⊆ openCylinder lo hi) :
    ∃ I : Finset ℤ, volume.restrict K ≤
      ∑ n ∈ I, volume.restrict (translatedCylinderCell lo hi n) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ)
  let N := ⌈R⌉ + 1
  let I := Finset.Icc (-N) N
  have hN : R ≤ (N : ℝ) := (Int.le_ceil R).trans (by simp [N])
  have hcover : K ⊆ ⋃ n ∈ I, translatedCylinderCell lo hi n := by
    intro p hp
    have hθ : |p.2| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hR (mem_image_of_mem Prod.snd hp)
    let n := ⌊p.2⌋
    have hfloor : (n : ℝ) ≤ p.2 := Int.floor_le _
    have hhigh : p.2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hn : n ∈ I := by
      rw [Finset.mem_Icc]
      constructor
      · apply Int.le_floor.mpr
        push_cast
        linarith only [(abs_le.mp hθ).1, hN]
      · exact_mod_cast hfloor.trans ((abs_le.mp hθ).2.trans hN)
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hn, ⟨hsub hp, ⟨hfloor, hhigh.le⟩⟩⟩⟩
  refine ⟨I, Measure.le_iff.2 fun E hE => ?_⟩
  rw [Measure.restrict_apply hE, Measure.finsetSum_apply]
  simp only [Measure.restrict_apply hE]
  calc
    _ ≤ volume (⋃ n ∈ I, E ∩ translatedCylinderCell lo hi n) := by
      apply measure_mono
      rintro p ⟨hEp, hKp⟩
      obtain ⟨n, hnp⟩ := mem_iUnion.mp (hcover hKp)
      obtain ⟨hn, hp⟩ := mem_iUnion.mp hnp
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hn, ⟨hEp, hp⟩⟩⟩
    _ ≤ _ := measure_biUnion_finset_le _ _

private theorem periodic_memLp_finset_cells {lo hi : ℝ} {f : Plane → ℂ}
    (hf : cylinderPeriodic f) (hL : MemLp f 2 (cylinderMeasure lo hi)) (I : Finset ℤ) :
    MemLp f 2 (∑ n ∈ I, volume.restrict (translatedCylinderCell lo hi n)) := by
  classical
  let μ (n : ℤ) := (volume : Measure Plane).restrict (translatedCylinderCell lo hi n)
  have hb (n : ℤ) : MemLp f 2 (μ n) := periodic_memLp_translatedCylinderCell hf hL n
  have hMeas : AEStronglyMeasurable f (∑ n ∈ I, μ n) := by
    induction I using Finset.cons_induction_on with
    | empty => simp
    | cons n s hn ih =>
      simpa only [Finset.sum_cons] using (hb n).aestronglyMeasurable.add_measure ih
  refine (memLp_two_iff_integrable_sq_norm hMeas).2 (integrable_finsetSum_measure.2 ?_)
  intro n _
  exact (memLp_two_iff_integrable_sq_norm (hb n).aestronglyMeasurable).mp (hb n)

theorem periodic_memLp_bounded_strip {lo hi : ℝ} {K : Set Plane}
    (hK : Bornology.IsBounded (Prod.snd '' K))
    (hsub : K ⊆ openCylinder lo hi) {f : Plane → ℂ} (hf : cylinderPeriodic f)
    (hL : MemLp f 2 (cylinderMeasure lo hi)) : MemLp f 2 (volume.restrict K) := by
  obtain ⟨I, hI⟩ := strip_measure_le_of_bounded_angle hK hsub
  exact (periodic_memLp_finset_cells hf hL I).mono_measure hI

theorem periodic_memLp_compact_strip {lo hi : ℝ} {K : Set Plane} (hK : IsCompact K)
    (hsub : K ⊆ openCylinder lo hi) {f : Plane → ℂ} (hf : cylinderPeriodic f)
    (hL : MemLp f 2 (cylinderMeasure lo hi)) : MemLp f 2 (volume.restrict K) :=
  periodic_memLp_bounded_strip (hK.image continuous_snd).isBounded hsub hf hL

theorem tendsto_periodic_eLpNorm_bounded_strip {lo hi : ℝ} {K : Set Plane}
    (hK : Bornology.IsBounded (Prod.snd '' K)) (hsub : K ⊆ openCylinder lo hi) {f : ℕ → Plane → ℂ}
    (hf : ∀ n, cylinderPeriodic (f n)) (hL : ∀ n, MemLp (f n) 2 (cylinderMeasure lo hi))
    (h : Tendsto (fun n => eLpNorm (f n) 2 (cylinderMeasure lo hi)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨I, hI⟩ := strip_measure_le_of_bounded_angle hK hsub
  let ν (n : ℤ) := (volume : Measure Plane).restrict (translatedCylinderCell lo hi n)
  let μ := cylinderMeasure lo hi
  have hSq (n : ℕ) : (eLpNorm (f n) 2 μ).toReal ^ 2 = ∫ p, ‖f n p‖ ^ 2 ∂μ := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hL n).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _)]
  have h0 : Tendsto (fun n => (eLpNorm (f n) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have hlim : Tendsto (fun n => (I.card : ℝ) * ∫ p, ‖f n p‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [hSq, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using (h0.pow 2).const_mul (I.card : ℝ)
  apply tendsto_eLpNorm_two_of_squared_error (fun n => periodic_memLp_bounded_strip hK hsub (hf n) (hL n))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
  intro n
  have hIs (k : ℤ) : Integrable (fun p => ‖f n p‖ ^ 2) (ν k) := by
    have hP := periodic_memLp_translatedCylinderCell (hf n) (hL n) k
    exact (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mp hP
  calc
    _ ≤ ∫ p, ‖f n p‖ ^ 2 ∂(∑ k ∈ I, ν k) :=
      integral_mono_measure hI (ae_of_all _ fun _ => sq_nonneg _)
        (integrable_finsetSum_measure.2 fun k _ => hIs k)
    _ = ∑ k ∈ I, ∫ p, ‖f n p‖ ^ 2 ∂ν k := integral_finsetSum_measure fun k _ => hIs k
    _ = _ := by
      simp only [ν, periodic_squared_integral_translatedCylinderCell (hf n), Finset.sum_const,
        nsmul_eq_mul, μ]

theorem tendsto_periodic_eLpNorm_compact_strip {lo hi : ℝ} {K : Set Plane}
    (hK : IsCompact K) (hsub : K ⊆ openCylinder lo hi) {f : ℕ → Plane → ℂ}
    (hf : ∀ n, cylinderPeriodic (f n)) (hL : ∀ n, MemLp (f n) 2 (cylinderMeasure lo hi))
    (h : Tendsto (fun n => eLpNorm (f n) 2 (cylinderMeasure lo hi)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict K)) atTop (𝓝 0) :=
  tendsto_periodic_eLpNorm_bounded_strip (hK.image continuous_snd).isBounded hsub hf hL h

end WP.V5.Stage1.FermiCollar
