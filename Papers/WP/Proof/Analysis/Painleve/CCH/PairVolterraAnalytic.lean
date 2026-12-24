import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraOperator

/-! Continuity and analyticity of the actual radial and anchor averages.
All parameter derivatives are derived from the literal integrands. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

/-- Joint continuity on a fixed compact interval implies continuity of its actual integral. -/
lemma pair_intervalIntegral_continuousOn {K : Set ℂ} {F : ℂ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (K ×ˢ Icc 0 1)) :
    ContinuousOn (fun z => ∫ t : ℝ in 0..1, F z t) K := by
  have hc : Continuous (fun p : K × ℝ => F p.1 (clipUnit p.2)) :=
    hF.comp_continuous
      (continuous_subtype_val.comp continuous_fst |>.prodMk
        (clipUnit_continuous.comp continuous_snd))
      (fun p => ⟨p.1.property, clipUnit_mem p.2⟩)
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : K) (t : ℝ) => F z (clipUnit t)) (μ := volume) hc (0 : ℝ) 1
  rw [continuousOn_iff_continuous_domRestrict]
  convert hI using 1
  funext z
  apply intervalIntegral.integral_congr
  intro t ht
  change F z t = F z (clipUnit t)
  rw [clipUnit_eq (by simpa only [uIcc_of_le zero_le_one] using ht)]

lemma pairKernelIntegrand_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (fun p : ℂ × ℝ =>
      (w p.2 : ℂ) * k (((p.2 : ℂ) - 1) * p.1) * A ((p.2 : ℂ) * p.1))
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) := by
  have hcW : ContinuousOn (fun p : ℂ × ℝ => (w p.2 : ℂ))
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hw).comp
      continuous_snd.continuousOn (fun p hp => hp.2)
  have hcK := hk.comp (show ContinuousOn (fun p : ℂ × ℝ => ((p.2 : ℂ) - 1) * p.1)
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) by fun_prop)
    (fun p hp => pair_kernel_mem hρ hp.1 hp.2)
  have hcA := hA.comp (show ContinuousOn (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1)
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) by fun_prop)
    (fun p hp => pair_radial_mem hρ hp.1 hp.2)
  exact (hcW.mul hcK).mul hcA

lemma pairAnchorIntegrand_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k A B : ℂ → ℂ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (fun p : ℂ × ℝ => k ((ρ : ℂ) * (p.2 : ℂ) - p.1) *
      ((Real.sqrt p.2 : ℂ) * A ((ρ : ℂ) * (p.2 : ℂ)) +
        B ((ρ : ℂ) * (p.2 : ℂ))))
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) := by
  have hcK := hk.comp (show ContinuousOn (fun p : ℂ × ℝ => (ρ : ℂ) * (p.2 : ℂ) - p.1)
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) by fun_prop)
    (fun p hp => pair_anchor_kernel_mem hρ hp.1 hp.2)
  have hcA := hA.comp (show ContinuousOn (fun p : ℂ × ℝ => (ρ : ℂ) * (p.2 : ℂ))
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) by fun_prop)
    (fun p hp => pair_anchor_mem hρ hp.2)
  have hcB := hB.comp (show ContinuousOn (fun p : ℂ × ℝ => (ρ : ℂ) * (p.2 : ℂ))
      (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1) by fun_prop)
    (fun p hp => pair_anchor_mem hρ hp.2)
  exact hcK.mul (((by fun_prop : ContinuousOn (fun p : ℂ × ℝ => (Real.sqrt p.2 : ℂ))
    (closedBall (0 : ℂ) ρ ×ˢ Icc (0 : ℝ) 1)).mul hcA).add hcB)

lemma pairKernelAverage_intervalIntegrable {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    IntervalIntegrable (fun t : ℝ =>
      (w t : ℂ) * k (((t : ℂ) - 1) * z) * A ((t : ℂ) * z)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (pairKernelIntegrand_continuousOn hρ hk hw hA).comp
    (show Continuous (fun t : ℝ => (z, t)) by fun_prop).continuousOn
    (fun t ht => ⟨hz, ht⟩)

lemma pairAnchorAverage_intervalIntegrable {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k A B : ℂ → ℂ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    IntervalIntegrable (fun t : ℝ => k ((ρ : ℂ) * (t : ℂ) - z) *
      ((Real.sqrt t : ℂ) * A ((ρ : ℂ) * (t : ℂ)) + B ((ρ : ℂ) * (t : ℂ))))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have hcK : ContinuousOn (fun t : ℝ => k ((ρ : ℂ) * (t : ℂ) - z)) (Icc 0 1) :=
    hk.comp (by fun_prop) (fun t ht => pair_anchor_kernel_mem hρ hz ht)
  have hcA : ContinuousOn (fun t : ℝ => A ((ρ : ℂ) * (t : ℂ))) (Icc 0 1) :=
    hA.comp (by fun_prop) (fun t ht => pair_anchor_mem hρ ht)
  have hcB : ContinuousOn (fun t : ℝ => B ((ρ : ℂ) * (t : ℂ))) (Icc 0 1) :=
    hB.comp (by fun_prop) (fun t ht => pair_anchor_mem hρ ht)
  exact hcK.mul (((by fun_prop : ContinuousOn (fun t : ℝ => (Real.sqrt t : ℂ))
    (Icc 0 1)).mul hcA).add hcB)

lemma pairKernelAverage_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (pairKernelAverage k w A) (closedBall (0 : ℂ) ρ) :=
  pair_intervalIntegral_continuousOn (pairKernelIntegrand_continuousOn hρ hk hw hA)

lemma pairAnchorAverage_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k A B : ℂ → ℂ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (pairAnchorAverage ρ k A B) (closedBall (0 : ℂ) ρ) :=
  continuousOn_const.mul
    (pair_intervalIntegral_continuousOn (pairAnchorIntegrand_continuousOn hρ hk hA hB))

/-- The radial average is holomorphic on the open disk. The weight need only be continuous
as a real interval function; in particular this includes the square-root weight at zero. -/
lemma pairKernelAverage_analyticOnNhd {ρ : ℝ} (hρ : 0 < ρ)
    {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ)) :
    AnalyticOnNhd ℂ (pairKernelAverage k w A) (ball (0 : ℂ) ρ) := by
  let U := ball (0 : ℂ) ρ
  let S := U ×ˢ Icc (0 : ℝ) 1
  let X : ℂ × ℝ → ℂ := fun p => ((p.2 : ℂ) - 1) * p.1
  let Y : ℂ × ℝ → ℂ := fun p => (p.2 : ℂ) * p.1
  have hX : Continuous X := by dsimp [X]; fun_prop
  have hY : Continuous Y := by dsimp [Y]; fun_prop
  have hmX : MapsTo X S (closedBall (0 : ℂ) (2 * ρ)) :=
    fun p hp => pair_kernel_mem hρ.le (ball_subset_closedBall hp.1) hp.2
  have hmY : MapsTo Y S U := fun p hp =>
    complex_real_fraction_mem (convex_ball (0 : ℂ) ρ) (mem_ball_self hρ) hp.1 hp.2
  have hcW : ContinuousOn (fun p : ℂ × ℝ => (w p.2 : ℂ)) S :=
    (Complex.continuous_ofReal.comp_continuousOn hw).comp
      continuous_snd.continuousOn (fun p hp => hp.2)
  have hcK : ContinuousOn (fun p => k (X p)) S :=
    hk.continuousOn.comp hX.continuousOn hmX
  have hcA : ContinuousOn (fun p => A (Y p)) S :=
    hA.continuousOn.comp hY.continuousOn hmY
  have hcK' : ContinuousOn (fun p => deriv k (X p)) S :=
    hk.deriv.continuousOn.comp hX.continuousOn hmX
  have hcA' : ContinuousOn (fun p => deriv A (Y p)) S :=
    hA.deriv.continuousOn.comp hY.continuousOn hmY
  let F : ℂ → ℝ → ℂ := fun z t =>
    (w t : ℂ) * k (((t : ℂ) - 1) * z) * A ((t : ℂ) * z)
  let D : ℂ → ℝ → ℂ := fun z t =>
    ((w t : ℂ) * (deriv k (((t : ℂ) - 1) * z) * ((t : ℂ) - 1))) * A ((t : ℂ) * z) +
      ((w t : ℂ) * k (((t : ℂ) - 1) * z)) * (deriv A ((t : ℂ) * z) * (t : ℂ))
  have hcF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S :=
    (hcW.mul hcK).mul hcA
  have hcD : ContinuousOn (fun p : ℂ × ℝ => D p.1 p.2) S := by
    exact ((hcW.mul (hcK'.mul (by fun_prop))).mul hcA).add
      ((hcW.mul hcK).mul (hcA'.mul (by fun_prop)))
  have hd (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun z => F z t) (D z t) z := by
    have hkd : HasDerivAt (fun z => k (((t : ℂ) - 1) * z))
        (deriv k (((t : ℂ) - 1) * z) * ((t : ℂ) - 1)) z := by
      simpa only [X, Function.comp_def, mul_one, id_eq] using
        ((hk _ (hmX (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_mul ((t : ℂ) - 1))
    have had : HasDerivAt (fun z => A ((t : ℂ) * z))
        (deriv A ((t : ℂ) * z) * (t : ℂ)) z := by
      simpa only [Y, Function.comp_def, mul_one, id_eq] using
        ((hA _ (hmY (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_mul (t : ℂ))
    exact (hkd.const_mul (w t : ℂ)).mul had
  have hdiff : DifferentiableOn ℂ (pairKernelAverage k w A) U := by
    intro z hz
    exact (hasDerivAt_unitInterval_integral_of_continuousOn
      isOpen_ball hcF hcD hd hz).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_ball

/-- Only the translated kernel depends on the complex variable in the anchor average.
Consequently the coefficient functions need continuity on the closed disk, not boundary
analyticity, to obtain analyticity of this average on the open disk. -/
lemma pairAnchorAverage_analyticOnNhd {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k A B : ℂ → ℂ}
    (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    AnalyticOnNhd ℂ (pairAnchorAverage ρ k A B) (ball (0 : ℂ) ρ) := by
  let U := ball (0 : ℂ) ρ
  let S := U ×ˢ Icc (0 : ℝ) 1
  let X : ℂ × ℝ → ℂ := fun p => (ρ : ℂ) * (p.2 : ℂ) - p.1
  have hX : Continuous X := by dsimp [X]; fun_prop
  have hmX : MapsTo X S (closedBall (0 : ℂ) (2 * ρ)) :=
    fun p hp => pair_anchor_kernel_mem hρ (ball_subset_closedBall hp.1) hp.2
  let H : ℝ → ℂ := fun t =>
    (Real.sqrt t : ℂ) * A ((ρ : ℂ) * (t : ℂ)) + B ((ρ : ℂ) * (t : ℂ))
  have hcA : ContinuousOn (fun t : ℝ => A ((ρ : ℂ) * (t : ℂ))) (Icc 0 1) :=
    hA.comp (by fun_prop) (fun t ht => pair_anchor_mem hρ ht)
  have hcB : ContinuousOn (fun t : ℝ => B ((ρ : ℂ) * (t : ℂ))) (Icc 0 1) :=
    hB.comp (by fun_prop) (fun t ht => pair_anchor_mem hρ ht)
  have hcH : ContinuousOn H (Icc 0 1) :=
    ((by fun_prop : ContinuousOn (fun t : ℝ => (Real.sqrt t : ℂ)) (Icc 0 1)).mul hcA).add hcB
  have hcH' : ContinuousOn (fun p : ℂ × ℝ => H p.2) S :=
    hcH.comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hcK : ContinuousOn (fun p => k (X p)) S :=
    hk.continuousOn.comp hX.continuousOn hmX
  have hcK' : ContinuousOn (fun p => deriv k (X p)) S :=
    hk.deriv.continuousOn.comp hX.continuousOn hmX
  let F : ℂ → ℝ → ℂ := fun z t => k ((ρ : ℂ) * (t : ℂ) - z) * H t
  let D : ℂ → ℝ → ℂ := fun z t =>
    (deriv k ((ρ : ℂ) * (t : ℂ) - z) * (-1)) * H t
  have hcF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S := hcK.mul hcH'
  have hcD : ContinuousOn (fun p : ℂ × ℝ => D p.1 p.2) S :=
    (hcK'.mul continuousOn_const).mul hcH'
  have hd (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun z => F z t) (D z t) z := by
    have hkd : HasDerivAt (fun z => k ((ρ : ℂ) * (t : ℂ) - z))
        (deriv k ((ρ : ℂ) * (t : ℂ) - z) * (-1)) z := by
      simpa only [X, Function.comp_def, id_eq] using
        ((hk _ (hmX (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_sub ((ρ : ℂ) * (t : ℂ)))
    exact hkd.mul_const (H t)
  have hdiff : DifferentiableOn ℂ (fun z => ∫ t : ℝ in 0..1, F z t) U := by
    intro z hz
    exact (hasDerivAt_unitInterval_integral_of_continuousOn
      isOpen_ball hcF hcD hd hz).differentiableAt.differentiableWithinAt
  exact analyticOnNhd_const.mul (hdiff.analyticOnNhd isOpen_ball)

end WP.Analysis.PainleveBorel
