import Papers.WP.Proof.HigherOrder.V5ExtractionOrderControl
import Papers.WP.Proof.HigherOrder.OptimalMarkedModel

/-! A genuine single-factorial marked remainder produces the real optimal
model needed for extraction. Near-one, nonvanishing, the source budget and the
relative exponential comparison are consequences, not additional fields. -/
noncomputable section
open Set
namespace WP.Analysis.V5
lemma gevrey_one_finite_correction_norm (a : ℕ → ℂ) (C B h : ℝ) (K : ℕ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hh : 0 < h) (ha0 : a 0 = 1)
    (ha : ∀ j, ‖a j‖ ≤ C*B^j*(j.factorial:ℝ))
    (hwindow : B*((K:ℝ)+1)/h ≤ 1/2) :
    ‖(∑ j ∈ Finset.range (K+1), a j/(h:ℂ)^j)-1‖ ≤ 2*C*B/h := by
  have he : (∑ j ∈ Finset.range (K+1), a j/(h:ℂ)^j)-1 =
      ∑ n ∈ Finset.range K, a (n+1)/(h:ℂ)^(n+1) := by
    rw [Finset.sum_range_succ']
    simp only [ha0,pow_zero,div_one,add_sub_cancel_right]
  have ht := gaussian_gevrey_one_unused_tail B h hB hh K 0 hwindow
  simp only [Nat.zero_add,Nat.sub_zero,Nat.factorial_one,Nat.cast_one,pow_one,mul_one] at ht
  simp only [Nat.add_comm] at ht
  rw [he]
  calc
    _ ≤ ∑ n ∈ Finset.range K, ‖a (n+1)/(h:ℂ)^(n+1)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range K, C*(B^(n+1)*((n+1).factorial:ℝ)/h^(n+1)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_div,norm_pow,Complex.norm_of_nonneg hh.le]
      exact (div_le_div_of_nonneg_right (ha (n+1)) (by positivity)).trans_eq (by ring)
    _ = C*(∑ n ∈ Finset.range K, B^(n+1)*((n+1).factorial:ℝ)/h^(n+1)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ C*(2*B/h) := mul_le_mul_of_nonneg_left ht hC
    _ = _ := by ring

lemma marked_optimal_model_gevrey_one_of_family
    (P : PsiTheory) (p : ℕ) (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C B c H0 : ℝ)
    (hC : 0 < C) (hB : 0 < B) (hc : 0 < c) (hH0 : 0 < H0)
    (hcover : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω)
    (hf0 : ∀ z, f 0 z = 1)
    (hrest : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → f j (Y:ℂ) = (HigherOrder.markedCoefficient P p j Y:ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C*B^j*(j.factorial:ℝ))
    (herr : ∀ g K : ℕ, H0 ≤ (complexity g p:ℝ) → (K:ℝ) ≤ c*(complexity g p:ℝ) →
      ∀ Y ∈ Ico (0:ℝ) y₀,
      |Real.pi*markedF P g p (XR Y)/markedModel g p Y -
        ∑ j ∈ Finset.range (K+1), HigherOrder.markedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) :
    ∃ κ a H : ℝ, 0 < κ ∧ 0 < a ∧ 0 < H ∧
      ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let J := ⌊κ*h⌋₊
      B*((J:ℝ)+1)/h ≤ 1/2 ∧
      (∀ z ∈ Ω, ‖HigherOrder.finiteMarkedFactor f h J z-1‖ ≤ 2*C*B/h ∧
        1/2 ≤ ‖HigherOrder.finiteMarkedFactor f h J z‖ ∧
        ‖HigherOrder.finiteMarkedFactor f h J z‖ ≤ 2 ∧
        HigherOrder.finiteMarkedFactor f h J z ≠ 0) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, HigherOrder.finiteMarkedFactor f h J (Y:ℂ) =
        (HigherOrder.realFiniteMarkedFactor P p h J Y:ℂ)) ∧
      (∀ Y ∈ Ico (0:ℝ) y₀,
        |(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
          HigherOrder.realFiniteMarkedFactor P p h J Y-1| ≤ 2*C*Real.exp (-a*h)) := by
  let c0 : ℝ := min c (1/(4*B))
  have hc0 : 0 < c0 := lt_min hc (by positivity)
  obtain ⟨κ,a,Ho,hκ,hκc0,ha,hHo,hopt⟩ := gevreyOne_optimal_scalar B c0 hB hc0
  have hκc : κ ≤ c := hκc0.trans (min_le_left _ _)
  have hκB : B*κ ≤ 1/4 := by
    have hcap := (le_div_iff₀ (by positivity : 0 < 4*B)).mp
      (hκc0.trans (min_le_right _ _))
    nlinarith
  let H : ℝ := max H0 (max Ho (max (4*B) (4*C*B)))
  have hH : 0 < H := hH0.trans_le (le_max_left _ _)
  refine ⟨κ,a,H,hκ,ha,hH,?_⟩
  intro g hg
  dsimp only
  let h : ℝ := complexity g p
  let J : ℕ := ⌊κ*h⌋₊
  have hh : 0 < h := hH.trans_le hg
  have hg0 : H0 ≤ h := (le_max_left _ _).trans hg
  have hgo : Ho ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have h4B : 4*B ≤ h := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have h4CB : 4*C*B ≤ h := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have hJ : (J:ℝ) ≤ κ*h := Nat.floor_le (mul_nonneg hκ.le hh.le)
  have hJc : (J:ℝ) ≤ c*h := hJ.trans (mul_le_mul_of_nonneg_right hκc hh.le)
  have hwindow : B*((J:ℝ)+1)/h ≤ 1/2 := by
    apply (div_le_iff₀ hh).mpr
    have he := mul_le_mul_of_nonneg_left hJ hB.le
    have he' := mul_le_mul_of_nonneg_right hκB hh.le
    nlinarith
  have hnear : ∀ z ∈ Ω, ‖HigherOrder.finiteMarkedFactor f h J z-1‖ ≤ 2*C*B/h := by
    intro z hz
    exact gevrey_one_finite_correction_norm (fun j => f j z) C B h J
      hC.le hB.le hh (hf0 z) (fun j => hbound j z hz) hwindow
  have hhalf : 2*C*B/h ≤ 1/2 := (div_le_iff₀ hh).mpr (by linarith)
  have hreal : ∀ Y ∈ Icc (0:ℝ) y₀, HigherOrder.finiteMarkedFactor f h J (Y:ℂ) =
      (HigherOrder.realFiniteMarkedFactor P p h J Y:ℂ) := by
    intro Y hY
    simp only [HigherOrder.finiteMarkedFactor,HigherOrder.realFiniteMarkedFactor,
      Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow]
    exact Finset.sum_congr rfl (fun j hj => by rw [hrest j Y hY])
  refine ⟨hwindow,?_,hreal,?_⟩
  · intro z hz
    exact ⟨hnear z hz,near_one_norm_bounds _ ((hnear z hz).trans hhalf)⟩
  · intro Y hY
    have hYc : Y ∈ Icc (0:ℝ) y₀ := ⟨hY.1,hY.2.le⟩
    have hPr : |HigherOrder.realFiniteMarkedFactor P p h J Y-1| ≤ 1/2 := by
      have hn := (hnear (Y:ℂ) (hcover Y hYc)).trans hhalf
      rw [hreal Y hYc,←Complex.ofReal_one,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs] at hn
      exact hn
    have he := herr g J hg0 hJc Y hY
    have ht := hopt h hgo
    change B^(J+1)*((J+1).factorial:ℝ)/h^(J+1) ≤ Real.exp (-a*h) at ht
    have he' : |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
        HigherOrder.realFiniteMarkedFactor P p h J Y| ≤ C*Real.exp (-a*h) := by
      apply he.trans
      convert mul_le_mul_of_nonneg_left ht hC.le using 1; ring
    simpa only [mul_assoc] using real_relative_error_of_near_one _ _ _ hPr he'
end WP.Analysis.V5
