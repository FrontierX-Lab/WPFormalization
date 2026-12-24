import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelNorm
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.PolynomialFourierDerivative
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PeriodizedAbelKernel

/-! The signed translation integral in Huang (5.36), in the original
period-one cusp coordinates. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory

private def translationThreshold (Y k : ℝ) : ℝ :=
  2 * Real.arsinh (k/(2*Y))

private theorem translation_threshold_pos {Y k : ℝ} (hY : 0 < Y) (hk : 0 < k) :
    0 < translationThreshold Y k :=
  mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (div_pos hk (by positivity)))

private theorem translation_threshold_le {Y k r : ℝ} (hY : 0 < Y) :
    translationThreshold Y k ≤ r ↔ k ≤ 2*Y*Real.sinh (r/2) := by
  unfold translationThreshold
  have h : (2 * Real.arsinh (k/(2*Y)) ≤ r) ↔ Real.arsinh (k/(2*Y)) ≤ r/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), mul_comm]
  rw [h, ← Real.sinh_le_sinh, Real.sinh_arsinh,
    div_le_iff₀ (by positivity : 0 < 2*Y), mul_comm (Real.sinh (r/2))]

set_option maxHeartbeats 1800000 in
-- The cusp displacement substitution requires the exact Jacobian and endpoint identities.
/-- One nonzero translation on the full height strip. The height variable is
changed to actual hyperbolic displacement, including the exact Jacobian. -/
theorem cusp_translation_integral (K : ℝ → ℝ) {Y k T : ℝ}
    (hY : 0 < Y) (hk : 0 < k)
    (hK : IntegrableOn (fun r => K r * Real.cosh (r / 2)) (Ioi 0) volume)
    (hSupport : ∀ r ≥ T, K r = 0) :
    IntegrableOn (fun y => K (2*Real.arsinh (k/(2*y)))/y^2) (Ioc 0 Y) volume ∧
      (∫ y in Ioc 0 Y, K (2*Real.arsinh (k/(2*y)))/y^2) =
        k⁻¹ * ∫ r in Icc (2*Real.arsinh (k/(2*Y))) T, K r * Real.cosh (r/2) := by
  let a := translationThreshold Y k
  let S (r : ℝ) := Real.sinh (r/2)
  let C (r : ℝ) := Real.cosh (r/2)
  let F (r : ℝ) := k/(2*S r)
  let D (r : ℝ) := -k*C r/(2*S r)^2
  let V (y : ℝ) := K (2*Real.arsinh (k/(2*y)))/y^2
  have ha : 0 < a := translation_threshold_pos hY hk
  have hS (r : ℝ) (hr : r ∈ Ici a) : 0 < S r :=
    Real.sinh_pos_iff.mpr (half_pos (ha.trans_le hr))
  have hF (r : ℝ) (hr : r ∈ Ici a) : 0 < F r :=
    div_pos hk (mul_pos (by norm_num) (hS r hr))
  have hInverse₁ (r : ℝ) (hr : r ∈ Ici a) :
      2*Real.arsinh (k/(2*F r)) = r := by
    have hDen : 0 < 2*S r := mul_pos (by norm_num) (hS r hr)
    have hInv : k/(2*F r) = S r := by
      dsimp only [F]
      field_simp [hk.ne', hDen.ne', (hS r hr).ne']
    rw [hInv]
    simp [S]
    ring
  have hImage : F '' Ici a = Ioc 0 Y := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      refine ⟨hF r hr, ?_⟩
      have hp : 0 < 2*S r := mul_pos (by norm_num) (hS r hr)
      have h := (translation_threshold_le (k := k) (r := r) hY).mp hr
      exact (div_le_iff₀ hp).mpr (by simpa only [S, mul_assoc, mul_left_comm] using h)
    · intro hy
      let r := 2*Real.arsinh (k/(2*y))
      have hS' : S r = k/(2*y) := by
        simp only [S,r]
        rw [show 2*Real.arsinh (k/(2*y))/2 = Real.arsinh (k/(2*y)) by ring,
          Real.sinh_arsinh]
      have hr : r ∈ Ici a := by
        change 2*Real.arsinh (k/(2*Y)) ≤ 2*Real.arsinh (k/(2*y))
        exact mul_le_mul_of_nonneg_left
          (Real.arsinh_le_arsinh.mpr
            (div_le_div_of_nonneg_left hk.le (by have := hy.1; positivity)
              (mul_le_mul_of_nonneg_left hy.2 (by norm_num)))) (by norm_num)
      refine ⟨r, hr, ?_⟩
      have hy0 : y ≠ 0 := ne_of_gt hy.1
      dsimp only [F]
      rw [hS']
      field_simp [hk.ne']
  have hInj : InjOn F (Ici a) := by
    intro r hr s hs he
    rw [← hInverse₁ r hr, ← hInverse₁ s hs, he]
  have hD (r : ℝ) (hr : r ∈ Ici a) : HasDerivWithinAt F (D r) (Ici a) r := by
    have hs : HasDerivAt S (C r * (1/2)) r :=
      by simpa only [S,C,Function.comp_def,id_eq] using
        (Real.hasDerivAt_sinh (r/2)).comp r ((hasDerivAt_id r).div_const 2)
    have hsc : 2*S r ≠ 0 := (mul_pos (by norm_num) (hS r hr)).ne'
    convert ((hasDerivAt_const r k).div (hs.const_mul 2) hsc).hasDerivWithinAt using 1
    dsimp only [D]
    ring
  have hJac (r : ℝ) (hr : r ∈ Ici a) :
      |D r| • V (F r) = k⁻¹ * (K r * C r) := by
    have hNeg : D r < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) (Real.cosh_pos _))
      (sq_pos_of_ne_zero (mul_pos (by norm_num) (hS r hr)).ne')
    rw [abs_of_neg hNeg, smul_eq_mul]
    dsimp only [V]
    rw [hInverse₁ r hr]
    dsimp only [D,F]
    field_simp [hk.ne', (hS r hr).ne']
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hD hInj V
  have hE := integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hD hInj V
  rw [hImage] at hI hE
  have hKI : IntegrableOn (fun r => k⁻¹ * (K r*C r)) (Ici a) volume :=
    (hK.mono_set fun r hr => ha.trans_le hr).const_mul k⁻¹
  refine ⟨hI.mpr (hKI.congr_fun (fun r hr => (hJac r hr).symm) measurableSet_Ici), ?_⟩
  change (∫ y in Ioc 0 Y, V y) = _
  rw [hE, setIntegral_congr_fun measurableSet_Ici hJac, integral_const_mul]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (fun _ hr => hr.1)
  intro r hr
  rw [hSupport r (le_of_not_ge (fun h => hr.2 ⟨hr.1,h⟩)), zero_mul]

set_option maxHeartbeats 1800000 in
-- The harmonic factor comparison exchanges the finite translation sum and integral.
/-- The signed width-one translation sum has exactly the finite harmonic
factor of Huang (5.36). The two translation orientations contribute equally. -/
theorem cusp_translation_harmonic_integral (K : ℝ → ℝ) {Y T : ℝ}
    (hY : 0 < Y)
    (hK : IntegrableOn (fun r => K r * Real.cosh (r / 2)) (Ioi 0) volume)
    (hSupport : ∀ r ≥ T, K r = 0) :
    2 * (∑' k : ℕ, if k = 0 then 0 else
      ∫ y in Ioc 0 Y, K (2*Real.arsinh ((k:ℝ)/(2*y)))/y^2) =
      2 * ∫ r in Icc 0 T, K r * Real.cosh (r/2) *
        ∑ k ∈ Finset.Icc 1 ⌊2*Y*Real.sinh (r/2)⌋₊, (k:ℝ)⁻¹ := by
  classical
  let U (r : ℝ) := 2*Y*Real.sinh (r/2)
  let B (r : ℝ) := K r * Real.cosh (r/2)
  let V (k : ℕ) : ℝ := if k = 0 then 0 else
    ∫ y in Ioc 0 Y, K (2*Real.arsinh ((k:ℝ)/(2*y)))/y^2
  let s := Finset.Icc 1 ⌊U T⌋₊
  let F (k : ℕ) : ℝ → ℝ :=
    (Ici (translationThreshold Y (k:ℝ))).indicator (fun r => (k:ℝ)⁻¹ * B r)
  have hU : Monotone U := fun x y hxy => mul_le_mul_of_nonneg_left
    (Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hxy (by norm_num)))
    (mul_nonneg (by norm_num) hY.le)
  have hUN (r : ℝ) (hr : 0 ≤ r) : 0 ≤ U r := mul_nonneg
    (mul_nonneg (by norm_num) hY.le) (Real.sinh_nonneg_iff.mpr (div_nonneg hr (by norm_num)))
  have hCut (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      r ∈ Ici (translationThreshold Y (k:ℝ)) ↔ k ≤ ⌊U r⌋₊ := by
    exact (translation_threshold_le (k := (k:ℝ)) (r := r) hY).trans
      ((Nat.le_floor_iff (hUN r hr)).symm)
  have hAt (k : ℕ) (hk : k ≠ 0) :
      V k = (k:ℝ)⁻¹ * ∫ r in Icc (translationThreshold Y (k:ℝ)) T, B r := by
    dsimp only [V]
    rw [ite_eq_right hk]
    exact (cusp_translation_integral K hY
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hK hSupport).2
  have hOutside (k : ℕ) (hk : k ∉ s) : V k = 0 := by
    by_cases h0 : k = 0
    · simp [V,h0]
    · have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hKT : T < translationThreshold Y (k:ℝ) := by
        by_contra! h
        have hT := (translation_threshold_pos hY hp).le.trans h
        exact hk (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0,(hCut k T hT).mp h⟩)
      rw [hAt k h0, Icc_eq_empty_of_lt hKT, setIntegral_empty, mul_zero]
  have hF (k : ℕ) (hk : k ∈ s) :
      IntegrableOn (F k) (Icc 0 T) volume ∧ V k = ∫ r in Icc 0 T, F k r := by
    have h0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hI :
        Ici (translationThreshold Y (k:ℝ)) ∩ Icc 0 T =
          Icc (translationThreshold Y (k:ℝ)) T := by
      ext r
      constructor
      · rintro ⟨hr₁,hr₂⟩
        exact ⟨hr₁,hr₂.2⟩
      · intro hr
        exact ⟨hr.1,⟨(translation_threshold_pos hY hp).le.trans hr.1,hr.2⟩⟩
    have hs : (volume.restrict (Icc 0 T)).restrict (Ici (translationThreshold Y (k:ℝ))) =
        volume.restrict (Icc (translationThreshold Y (k:ℝ)) T) := by
      rw [Measure.restrict_restrict measurableSet_Ici,hI]
    constructor
    · unfold F
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici]
      change Integrable _ ((volume.restrict (Icc 0 T)).restrict
        (Ici (translationThreshold Y (k:ℝ))))
      rw [hs]
      exact (hK.mono_set fun r hr => (translation_threshold_pos hY hp).trans_le hr.1).const_mul _
    · unfold F
      rw [hAt k h0, integral_indicator measurableSet_Ici, hs, integral_const_mul]
  have hSum (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
      (∑ k ∈ s, F k r) = B r * ∑ k ∈ Finset.Icc 1 ⌊U r⌋₊, (k:ℝ)⁻¹ := by
    let t := Finset.Icc 1 ⌊U r⌋₊
    have ht : t ⊆ s := Finset.Icc_subset_Icc_right (Nat.floor_mono (hU hr.2))
    calc
      _ = ∑ k ∈ t, F k r := by
        symm
        apply Finset.sum_subset ht
        intro k hks hkt
        apply indicator_of_notMem
        intro hcut
        exact hkt (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hks).1,(hCut k r hr.1).mp hcut⟩)
      _ = ∑ k ∈ t, B r * (k:ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k hkt
        unfold F
        rw [indicator_of_mem ((hCut k r hr.1).mpr (Finset.mem_Icc.mp hkt).2),mul_comm]
      _ = _ := (Finset.mul_sum t (fun k : ℕ => (k:ℝ)⁻¹) (B r)).symm
  change 2 * (∑' k, V k) = 2 * ∫ r in Icc 0 T, B r * _
  rw [tsum_eq_sum hOutside]
  congr 1
  calc
    (∑ k ∈ s, V k) = ∑ k ∈ s, ∫ r in Icc 0 T, F k r :=
      Finset.sum_congr rfl (fun k hk => (hF k hk).2)
    _ = ∫ r in Icc 0 T, ∑ k ∈ s, F k r :=
      (integral_finsetSum s (fun k hk => (hF k hk).1)).symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc hSum

set_option maxHeartbeats 1800000 in
-- The signed sum separates the two translation orientations with a support cutoff.
/-- The two orientations in the signed sum correspond to the actual
nonzero integer translations, with one term for each. -/
theorem cusp_integer_translation_harmonic_integral (K : ℝ → ℝ) {Y T : ℝ}
    (hY : 0 < Y)
    (hK : IntegrableOn (fun r => K r * Real.cosh (r / 2)) (Ioi 0) volume)
    (hSupport : ∀ r ≥ T, K r = 0) :
    (∑' k : ℤ, if k = 0 then 0 else
      ∫ y in Ioc 0 Y, K (2*Real.arsinh (|(k:ℝ)|/(2*y)))/y^2) =
      2 * ∫ r in Icc 0 T, K r * Real.cosh (r/2) *
        ∑ k ∈ Finset.Icc 1 ⌊2*Y*Real.sinh (r/2)⌋₊, (k:ℝ)⁻¹ := by
  let N := ⌊2*Y*Real.sinh (T/2)⌋₊
  let U (k : ℤ) := if k = 0 then 0 else
    ∫ y in Ioc 0 Y, K (2*Real.arsinh (|(k:ℝ)|/(2*y)))/y^2
  have hEven : Function.Even U := by
    intro k
    simp [U]
  have hFin : (Function.support U).Finite := by
    refine (Finset.Icc (-(N:ℤ)) (N:ℤ)).finite_toSet.subset ?_
    intro k hk
    have h0 : k ≠ 0 := by intro he; exact hk (by simp [U,he])
    have h0r : (k:ℝ) ≠ 0 := by exact_mod_cast h0
    have hp : 0 < |(k:ℝ)| := abs_pos.mpr h0r
    have hT : translationThreshold Y |(k:ℝ)| ≤ T := by
      by_contra! h
      apply hk
      dsimp only [U]
      rw [ite_eq_right h0, (cusp_translation_integral K hY hp hK hSupport).2]
      change |(k:ℝ)|⁻¹ * (∫ r in Icc (translationThreshold Y |(k:ℝ)|) T,
        K r * Real.cosh (r/2)) = 0
      rw [Icc_eq_empty_of_lt h, setIntegral_empty, mul_zero]
    have hT₀ := (translation_threshold_pos hY hp).le.trans hT
    have hc : (k.natAbs : ℝ) ≤ 2*Y*Real.sinh (T/2) := by
      have hcast : (k.natAbs : ℝ) = |(k:ℝ)| := by
        calc
          _ = ((k.natAbs:ℤ):ℝ) := (Int.cast_natCast k.natAbs).symm
          _ = _ := (congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs k)).trans Int.cast_abs
      rw [hcast]
      exact (translation_threshold_le hY).mp hT
    have hN : k.natAbs ≤ N := (Nat.le_floor_iff (by
      exact mul_nonneg (mul_nonneg (by norm_num) hY.le)
        (Real.sinh_nonneg_iff.mpr (div_nonneg hT₀ (by norm_num))))).mpr hc
    have hZi : |k| ≤ (N:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hN
    exact Finset.mem_Icc.mpr (abs_le.mp hZi)
  have hSu : Summable U := summable_of_hasFiniteSupport hFin
  have hZero : U 0 = 0 := by simp [U]
  change (∑' k, U k) = _
  calc
    _ = (∑' k, U k) + U 0 := by rw [hZero, add_zero]
    _ = (∑' k : ℕ, (U (k:ℤ) + U (-(k:ℤ)))) := (tsum_nat_add_neg hSu).symm
    _ = 2 * (∑' k : ℕ, U (k:ℤ)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [hEven (k:ℤ), two_mul]
    _ = _ := by
      rw [← cusp_translation_harmonic_integral K hY hK hSupport]
      congr 1
      apply tsum_congr
      intro k
      simp only [U, Int.natCast_eq_zero, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

set_option maxHeartbeats 1800000 in
-- The literal cusp term uses the same Abel kernel after the signed change of variables.
/-- The original parabolic trace scalar equals the two signed primitive
orientations integrated over the period-one height strip. The literal Abel
kernel and actual common cutoff are used on both sides. -/
theorem original_parabolic_term_eq_cusp_translation_sum
    (b : HuangBump) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (Q : ℕ) (q : Polynomial ℝ) (hDeg : (Polynomial.X*q).natDegree ≤ Q) :
    DetectorProof.parabolicTerm b q L Q =
      ∑' k : ℤ, if k = 0 then 0 else ∫ y in Ioc 0 (DetectorProof.truncationHeight L Q),
        DetectorProof.radialKernel (huangPolynomialTest b (Polynomial.X*q))
          (2*Real.arsinh (|(k:ℝ)|/(2*y)))/y^2 := by
  let H := huangPolynomialTest b (Polynomial.X*q)
  let T := (Q:ℝ)*L
  let Y := DetectorProof.truncationHeight L Q
  have hT := CriticalCountProof.polynomial_test_admissible b L B hL hB
    hTests (Polynomial.X*q) Q hDeg
  have hS : ContDiff ℝ (⊤ : ℕ∞) H := original_polynomial_test_smooth b (Polynomial.X*q)
  have hD : Integrable (deriv H) := (hS.continuous_deriv (by simp)).integrable_of_hasCompactSupport
    (huang_test_hasCompactSupport hT).deriv
  have hY : 0 < Y := by unfold Y DetectorProof.truncationHeight; positivity
  have hSupport (r : ℝ) (hr : T ≤ r) : DetectorProof.radialKernel H r = 0 :=
    AmbientSpectral.radialKernel_zero_outside H T
      (fun u hu => hT.2.2.2.2.2 u (hu.trans_le (le_abs_self u))) hr
  exact (cusp_integer_translation_harmonic_integral (DetectorProof.radialKernel H) hY
    (abel_weighted_absolute_integral (deriv H) (hS.continuous_deriv (by simp)).measurable
      hD.integrableOn).1 hSupport).symm

end WP.V5.Spectral.ActualTraceDeterministic
