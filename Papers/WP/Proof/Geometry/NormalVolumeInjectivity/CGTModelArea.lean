import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.Specification
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact comparison disk area and the final finite-sheet arithmetic of
the original compact Cheeger–Gromov–Taylor bound. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

/-- The modeled area density in a tangent plane whose initial metric is a
constant positive multiple of the Euclidean metric. -/
def negativeModelTangentDensity (K m : ℝ) (x : ℂ) : ℝ :=
  m * (Real.sinh (Real.sqrt K * Real.sqrt m * ‖x‖) / (Real.sqrt K * Real.sqrt m * ‖x‖))

theorem negativeModelDiskArea_positive {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    0 < negativeModelDiskArea K R := by
  unfold negativeModelDiskArea
  have hc := Real.one_lt_cosh.mpr (mul_ne_zero (Real.sqrt_pos.mpr hK).ne' hR.ne')
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hc)) hK

/-- Integrating the radial hyperbolic model density on the actual physical
velocity disk gives exactly the disk area in the original CGT specification. -/
theorem integral_negativeModelTangentDensity {K m R : ℝ}
    (hK : 0 < K) (hm : 0 < m) (hR : 0 < R) :
    (∫ x in ball (0 : ℂ) (R / Real.sqrt m), negativeModelTangentDensity K m x) =
      negativeModelDiskArea K R := by
  classical
  let ρ := R / Real.sqrt m
  let c := Real.sqrt K * Real.sqrt m
  let D := ball (0 : ℂ) ρ
  let Ω := polarCoord.target
  let Θ := Ioo (-Real.pi) Real.pi
  let T := Ioo (0 : ℝ) ρ ×ˢ Θ
  let F (t : ℝ) := m * Real.sinh (c * t) / c
  let H (t : ℝ) := m * Real.cosh (c * t) / c ^ 2
  have hRoot : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hρ : 0 < ρ := div_pos hR hRoot
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hK) hRoot
  have hT : T ⊆ Ω := fun z hz ↦ ⟨hz.1.1, hz.2⟩
  have hTm : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  have hPolar :
      (∫ x in D, negativeModelTangentDensity K m x) = ∫ z in T, F z.1 := by
    rw [← integral_indicator isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
    calc
      _ = ∫ z in Ω, T.indicator (fun z : ℝ × ℝ ↦ F z.1) z := by
        apply setIntegral_congr_fun polarCoord.open_target.measurableSet
        intro z hz
        have hz0 : 0 < z.1 := hz.1
        have hZnorm : ‖Complex.polarCoord.symm z‖ = z.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hz0]
        have hZ : Complex.polarCoord.symm z ∈ D ↔ z ∈ T := by
          change Complex.polarCoord.symm z ∈ ball (0 : ℂ) ρ ↔ z.1 ∈ Ioo 0 ρ ∧ z.2 ∈ Θ
          rw [mem_ball, dist_zero_right, hZnorm]
          exact ⟨fun h ↦ ⟨⟨hz0, h⟩, hz.2⟩, fun h ↦ h.1.2⟩
        change z.1 • D.indicator (negativeModelTangentDensity K m) (Complex.polarCoord.symm z) =
          T.indicator (fun y : ℝ × ℝ ↦ F y.1) z
        by_cases hIn : z ∈ T
        · rw [indicator_of_mem (hZ.mpr hIn), indicator_of_mem hIn]
          change z.1 * (m * (Real.sinh (c * ‖Complex.polarCoord.symm z‖) /
            (c * ‖Complex.polarCoord.symm z‖))) = F z.1
          rw [hZnorm]
          dsimp [F]
          field_simp [hc.ne', hz0.ne']
        · rw [indicator_of_notMem (fun h ↦ hIn (hZ.mp h)), indicator_of_notMem hIn, smul_zero]
      _ = _ := by rw [integral_indicator hTm, Measure.restrict_restrict hTm, inter_eq_left.mpr hT]
  have hProd : (∫ z in T, F z.1) =
      (∫ t in Ioo 0 ρ, F t) * (∫ t in Θ, (1 : ℝ)) := by
    change (∫ z in T, F z.1 ∂(volume : Measure ℝ).prod (volume : Measure ℝ)) = _
    simpa only [T, mul_one] using setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) F (fun _ ↦ (1 : ℝ)) (Ioo 0 ρ) Θ
  have hAngle : (∫ t in Θ, (1 : ℝ)) = 2 * Real.pi := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ]
    change (volume (Ioo (-Real.pi) Real.pi)).toReal • (1 : ℝ) = _
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
    ring
  have hDer (t : ℝ) : HasDerivAt H (F t) t := by
    have ht : HasDerivAt (fun a : ℝ ↦ c * a) c t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
    have hD := (((Real.hasDerivAt_cosh (c * t)).comp t ht).const_mul m).div_const (c ^ 2)
    change HasDerivAt H (m * (Real.sinh (c * t) * c) / c ^ 2) t at hD
    convert hD using 1
    dsimp only [F]
    field_simp [hc.ne']
  have hCont : Continuous F :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).const_mul m |>.div_const c
  have hRadial : (∫ t in Ioo 0 ρ, F t) = H ρ - H 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hDer t) (hCont.intervalIntegrable _ _)
  have hcρ : c * ρ = Real.sqrt K * R := by
    dsimp only [c, ρ]
    field_simp [hRoot.ne']
  have hcSq : c ^ 2 = K * m := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hm.le]
  change (∫ x in D, negativeModelTangentDensity K m x) = _
  rw [hPolar, hProd, hAngle, hRadial]
  dsimp only [H, negativeModelDiskArea]
  rw [hcρ, hcSq, mul_zero, Real.cosh_zero]
  field_simp [hm.ne', hK.ne']

/-- The hyperbolic model comparison bound may be integrated as an ENNReal
density without a finiteness assumption on the actual pushforward area. -/
theorem lintegral_negativeModelTangentDensity {K m R : ℝ}
    (hK : 0 < K) (hm : 0 < m) (hR : 0 < R) :
    (∫⁻ x in ball (0 : ℂ) (R / Real.sqrt m), ENNReal.ofReal (negativeModelTangentDensity K m x)) =
      ENNReal.ofReal (negativeModelDiskArea K R) := by
  have hI := integral_negativeModelTangentDensity hK hm hR
  have hInt : IntegrableOn (negativeModelTangentDensity K m) (ball 0 (R / Real.sqrt m)) := by
    by_contra hi
    rw [integral_undef hi] at hI
    exact (negativeModelDiskArea_positive hK hR).ne' hI.symm
  have hNonneg (z : ℂ) : 0 ≤ negativeModelTangentDensity K m z := by
    unfold negativeModelTangentDensity
    have hx : 0 ≤ Real.sqrt K * Real.sqrt m * ‖z‖ := by positivity
    have hs : 0 ≤ Real.sinh (Real.sqrt K * Real.sqrt m * ‖z‖) := by
      rcases hx.eq_or_lt with h0 | hpos
      · rw [← h0, Real.sinh_zero]
      · exact (Real.sinh_pos_iff.mpr hpos).le
    exact mul_nonneg hm.le (div_nonneg hs hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg), hI]

/-- Count all strictly shorter iterates, including the integer threshold case. -/
theorem exists_repetition_count {r l : ℝ} (hr : 0 < r) (hl : 0 < l) :
    ∃ N : ℕ, (N : ℝ) * (2 * l) < r ∧ r ≤ ((N : ℝ) + 1) * (2 * l) := by
  let q := r / (2 * l)
  have hL : 0 < 2 * l := by positivity
  have hq : 0 < q := div_pos hr hL
  let N := ⌈q⌉₊ - 1
  have hN : N + 1 = ⌈q⌉₊ := Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr hq)
  have h1 : (N : ℝ) < q := Nat.add_one_le_ceil_iff.mp hN.le
  have h2 : q ≤ (N : ℝ) + 1 := by exact_mod_cast hN ▸ (Nat.le_ceil q)
  exact ⟨N, (lt_div_iff₀ hL).mp h1, (div_le_iff₀ hL).mp h2⟩

/-- The final area-to-length implication for the exact frozen CGT constant. -/
theorem cgtRadiusBound_le_of_repetition_volumes {K r v l : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hv : 0 < v) (hl : 0 < l)
    (hCount : ∀ N : ℕ, (N : ℝ) * (2 * l) < r →
      (N : ℝ) * v ≤ negativeModelDiskArea K (2 * r)) :
    cgtRadiusBound K r v ≤ l := by
  obtain ⟨N, hLength, hAdd⟩ := exists_repetition_count hr hl
  have hN := (le_div_iff₀ hv).mpr (hCount N hLength)
  have hArea : 0 < negativeModelDiskArea K (2 * r) := negativeModelDiskArea_positive hK (by positivity)
  have hPositive : 0 < 1 + negativeModelDiskArea K (2 * r) / v := by positivity
  calc
    cgtRadiusBound K r v =
      (r / 2) / (1 + negativeModelDiskArea K (2 * r) / v) := rfl
    _ ≤ l := (div_le_iff₀ hPositive).mpr (by
      have H := mul_le_mul_of_nonneg_right (add_le_add_right hN 1) (by positivity : 0 ≤ 2 * l)
      linarith only [hAdd, H])

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
