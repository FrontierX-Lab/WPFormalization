import Papers.WP.Proof.HigherOrder.V5ActualSourceFiniteModel
import Papers.WP.Proof.HigherOrder.V5ActualMarkedSourceFamily
import Papers.WP.Proof.HigherOrder.V5MarkedOptimalModel

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_real_optimal_comparison_of_marked_family (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cf Bf cFE HFE : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cf Bf) (hL0 : ∀ z : ℂ, L 0 z = 1)
    (hcFE : 0 < cFE) (_hHFE : 0 < HFE)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hFE : ∀ g K : ℕ, HFE ≤ (complexity g p:ℝ) → (K:ℝ) ≤ cFE*(complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
        ∑ s ∈ Finset.range (K+1), markedCoefficient P p s Y/(complexity g p:ℝ)^s| ≤
          Cf*Bf^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) :
    ∃ κ a0 C H : ℝ, 0 < κ ∧ κ ≤ cFE ∧ κ*Bf < 1/2 ∧ 0 < a0 ∧ 1 ≤ C ∧ 1 < H ∧
      ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
        let h : ℝ := complexity g p
        let J := ⌊κ*h⌋₊
        Bf*((J:ℝ)+1)/h < 1/2 ∧
        (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ C/h) ∧
        AnalyticOnNhd ℂ (sourceFiniteModel g p L S Bc Yc κ) U ∧
        (∀ x ∈ Ico (0:ℝ) xCritical,
          sourceFiniteModel g p L S Bc Yc κ x =
            ((markedModel g p (inverseY x)/Real.pi*realFiniteMarkedFactor P p h J (inverseY x):ℝ):ℂ) ∧
          sourceMarkedFunction P g p x = (markedF P g p x:ℂ) ∧
          sourceFiniteModel g p L S Bc Yc κ x ≠ 0 ∧ sourceMarkedFunction P g p x ≠ 0 ∧
          ‖sourceModelRelativeError P g p L S Bc Yc κ x‖ ≤ C*Real.exp (-a0*h)) ∧
        (Bf*((J:ℝ)+1)/h ≤ 1/2 ∧
          (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ 2*Cf*Bf/h ∧
            1/2 ≤ ‖finiteMarkedFactor L h J z‖ ∧ ‖finiteMarkedFactor L h J z‖ ≤ 2 ∧
            finiteMarkedFactor L h J z ≠ 0) ∧
          (∀ Y ∈ Icc (0:ℝ) y₀, finiteMarkedFactor L h J Y = (realFiniteMarkedFactor P p h J Y:ℂ)) ∧
          (∀ Y ∈ Ico (0:ℝ) y₀, |(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
            realFiniteMarkedFactor P p h J Y-1| ≤ 2*Cf*Real.exp (-a0*h))) := by
  obtain ⟨_hΩ,hcover,hCf,hBf,hLa,_hL0Ω,hLr,hLb⟩ := hfamily
  let c0 : ℝ := min cFE (1/(8*Bf))
  have hc0 : 0 < c0 := lt_min hcFE (by positivity)
  obtain ⟨κ,a0,Ho,hκ,hκc,ha0,hHo,hopt⟩ := WP.Analysis.V5.gevreyOne_optimal_scalar Bf c0 hBf hc0
  have hκFE : κ ≤ cFE := hκc.trans (min_le_left _ _)
  have hκB : κ*Bf ≤ 1/8 := by
    have he := (le_div_iff₀ (by positivity : (0:ℝ)<8*Bf)).mp (hκc.trans (min_le_right _ _))
    nlinarith
  let H : ℝ := max 2 (max HFE (max Ho (max (16*Bf) (16*Cf*Bf))))
  let C : ℝ := 1+2*Cf+2*Cf*Bf
  have hCBp : 0 < 2*Cf*Bf := by positivity
  have hC : 1 ≤ C := by dsimp only [C];linarith
  have hC1 : 2*Cf ≤ C := by dsimp only [C];linarith
  have hC2 : 2*Cf*Bf ≤ C := by dsimp only [C];linarith
  have hH : 1 < H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨κ,a0,C,H,hκ,hκFE,by linarith,ha0,hC,hH,?_⟩
  intro g hg
  dsimp only
  let h : ℝ := complexity g p
  let J : ℕ := ⌊κ*h⌋₊
  have hh : 0 < h := (zero_lt_one.trans hH).trans_le hg
  have hs : Stable g p := by
    have hn : 0 < complexity g p := by
      have he : 0 < (complexity g p:ℝ) := hh
      exact_mod_cast he
    unfold Stable complexity at *
    omega
  have hgFE : HFE ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hgO : Ho ≤ h := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have hB : 16*Bf ≤ h := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hg
  have hCB : 16*Cf*Bf ≤ h := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hg
  have hJ : (J:ℝ) ≤ κ*h := Nat.floor_le (mul_nonneg hκ.le hh.le)
  have hJFE : (J:ℝ) ≤ cFE*h := hJ.trans (mul_le_mul_of_nonneg_right hκFE hh.le)
  have hbudget : Bf*((J:ℝ)+1)/h < 1/2 := by
    apply (div_lt_iff₀ hh).mpr
    have hm := mul_le_mul_of_nonneg_left hJ hBf.le
    have hm' := mul_le_mul_of_nonneg_right hκB hh.le
    nlinarith
  have hnear (z : ℂ) (hz : z ∈ Ω) : ‖finiteMarkedFactor L h J z-1‖ ≤ 2*Cf*Bf/h := by
    exact WP.Analysis.V5.gevrey_one_finite_correction_norm (fun j => L j z) Cf Bf h J
      hCf.le hBf.le hh (hL0 z) (fun j => hLb j z hz) hbudget.le
  have hhalf : 2*Cf*Bf/h ≤ 1/2 := (div_le_iff₀ hh).mpr (by linarith)
  have hreal (Y : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) : finiteMarkedFactor L h J Y =
      (realFiniteMarkedFactor P p h J Y:ℂ) := by
    simp only [finiteMarkedFactor,realFiniteMarkedFactor,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow]
    exact Finset.sum_congr rfl (fun j hj => by rw [hLr j Y hY])
  refine ⟨hbudget,?_,source_finite_model_holomorphic g p Ω U L S Bc Yc κ hsource hLa,?_,?_⟩
  · intro z hz
    exact (hnear z hz).trans (div_le_div_of_nonneg_right hC2 hh.le)
  · intro x hx
    have hY := inverseY_branch x hx
    have hYc : inverseY x ∈ Icc (0:ℝ) y₀ := ⟨hY.1.1,hY.1.2.le⟩
    have hPr : |realFiniteMarkedFactor P p h J (inverseY x)-1| ≤ 1/2 := by
      have he := (hnear (inverseY x:ℂ) (hcover _ hYc)).trans hhalf
      rw [hreal (inverseY x) hYc,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
      exact he
    have hPp : 0 < realFiniteMarkedFactor P p h J (inverseY x) := by
      have he := (abs_le.mp hPr).1
      linarith
    have hMp := markedModel_pos_parameter g p hs (inverseY x) hY.1
    have hFp := markedF_positive_cusp_weight P g p hp hs x hx
    have hM := source_finite_model_physical P g p Ω U L S Bc Yc κ hsource hLr x hx
    have hF := source_marked_function_physical P g p x hx
    refine ⟨hM,hF,?_,?_,?_⟩
    · rw [hM]
      exact Complex.ofReal_ne_zero.mpr (mul_pos (div_pos hMp Real.pi_pos) hPp).ne'
    · rw [hF]
      exact Complex.ofReal_ne_zero.mpr hFp.ne'
    · have he := hFE g J hgFE hJFE (inverseY x) hY.1
      rw [hY.2] at he
      have ht := hopt h hgO
      change Bf^(J+1)*((J+1).factorial:ℝ)/h^(J+1) ≤ Real.exp (-a0*h) at ht
      have he' : |Real.pi*markedF P g p x/markedModel g p (inverseY x)-
          realFiniteMarkedFactor P p h J (inverseY x)| ≤ Cf*Real.exp (-a0*h) := by
        apply he.trans
        convert! mul_le_mul_of_nonneg_left ht hCf.le using 1;ring
      have hrel := WP.Analysis.real_relative_error_of_near_one _ _ _ hPr he'
      unfold sourceModelRelativeError
      rw [hF,hM,←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have hid : markedF P g p x/(markedModel g p (inverseY x)/Real.pi*realFiniteMarkedFactor P p h J (inverseY x)) =
          (Real.pi*markedF P g p x/markedModel g p (inverseY x))/realFiniteMarkedFactor P p h J (inverseY x) := by
        field_simp
      rw [hid]
      exact hrel.trans (by
        convert! mul_le_mul_of_nonneg_right hC1 (Real.exp_pos (-a0*h)).le using 1;ring)

  · refine ⟨hbudget.le,?_,hreal,?_⟩
    · intro z hz
      exact ⟨hnear z hz,WP.Analysis.near_one_norm_bounds _ ((hnear z hz).trans hhalf)⟩
    · intro Y hY
      have hYc : Y ∈ Icc (0:ℝ) y₀ := ⟨hY.1,hY.2.le⟩
      have hPr : |realFiniteMarkedFactor P p h J Y-1| ≤ 1/2 := by
        have he := (hnear (Y:ℂ) (hcover Y hYc)).trans hhalf
        rw [hreal Y hYc,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
        exact he
      have he := hFE g J hgFE hJFE Y hY
      have ht := hopt h hgO
      change Bf^(J+1)*((J+1).factorial:ℝ)/h^(J+1) ≤ Real.exp (-a0*h) at ht
      have he' : |Real.pi*markedF P g p (XR Y)/markedModel g p Y-realFiniteMarkedFactor P p h J Y| ≤
          Cf*Real.exp (-a0*h) := by
        apply he.trans
        convert! mul_le_mul_of_nonneg_left ht hCf.le using 1;ring
      simpa only [mul_assoc] using WP.Analysis.real_relative_error_of_near_one _ _ _ hPr he'

end WP.HigherOrder.V5
