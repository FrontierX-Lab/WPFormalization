import Mathlib

/-! Local uniqueness near the positive endpoint for the literal real Volterra equation.
All kernel bounds and derivative estimates are derived from the stated continuous functions. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

lemma realVolterra_kernel_mem {ρ s t : ℝ} (hρ : 0 ≤ ρ)
    (hs : s ∈ Icc (ρ / 2) ρ) (ht : t ∈ Icc (ρ / 2) ρ) :
    (s : ℂ) - (t : ℂ) ∈ closedBall (0 : ℂ) (2 * ρ) := by
  rw [mem_closedBall, dist_zero_right, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

lemma realVolterra_intervalIntegrable {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℂ → ℂ} {f : ℝ → ℂ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hf : ContinuousOn f (Icc (ρ / 2) ρ)) {t : ℝ} (ht : t ∈ Icc (ρ / 2) ρ) :
    IntervalIntegrable (fun s : ℝ => k ((s : ℂ) - (t : ℂ)) * f s) volume ρ t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_ge ht.2]
  have hsub : Icc t ρ ⊆ Icc (ρ / 2) ρ := fun s hs => ⟨ht.1.trans hs.1, hs.2⟩
  exact (hk.comp (by fun_prop)
    (fun s hs => realVolterra_kernel_mem hρ (hsub hs) ht)).mul (hf.mono hsub)

/-- Subtraction of the actual equations gives the exact homogeneous equation for the difference. -/
lemma realVolterra_difference_equation {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k : ℂ → ℂ} {F f g : ℝ → ℂ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hf : ContinuousOn f (Icc (ρ / 2) ρ))
    (hg : ContinuousOn g (Icc (ρ / 2) ρ))
    (hfd : DifferentiableOn ℝ f (Ioo (ρ / 2) ρ))
    (hgd : DifferentiableOn ℝ g (Ioo (ρ / 2) ρ))
    {t : ℝ} (ht : t ∈ Ioo (ρ / 2) ρ)
    (hef : (2 - (t : ℂ)) * ((t : ℂ) * deriv f t - (1 / 2 : ℂ) * f t) =
      F t - (∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * f s) - ((t : ℂ) / 2) * f t)
    (heg : (2 - (t : ℂ)) * ((t : ℂ) * deriv g t - (1 / 2 : ℂ) * g t) =
      F t - (∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * g s) - ((t : ℂ) / 2) * g t) :
    ((t : ℂ) * (2 - (t : ℂ))) * deriv (fun s => f s - g s) t =
      (1 - (t : ℂ)) * (f t - g t) -
        ∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * (f s - g s) := by
  have hdf : DifferentiableAt ℝ f t := (hfd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hdg : DifferentiableAt ℝ g t := (hgd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  change ((t : ℂ) * (2 - (t : ℂ))) * deriv (f - g) t = _
  rw [deriv_sub hdf hdg]
  have hI : (∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * (f s - g s)) =
      (∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * f s) -
      (∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * g s) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub
      (realVolterra_intervalIntegrable hρ hk hf (Ioo_subset_Icc_self ht))
      (realVolterra_intervalIntegrable hρ hk hg (Ioo_subset_Icc_self ht))
  linear_combination hef - heg + hI

/-- A uniform bound for the derivative follows from the literal homogeneous Volterra equation. -/
lemma realVolterra_deriv_bound {ρ δ C M : ℝ} (hρ : 0 < ρ) (hρquarter : ρ < 1 / 4)
    (hδ : 0 < δ) (hδhalf : δ < ρ / 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {k : ℂ → ℂ} {d : ℝ → ℂ}
    (hk : ∀ w ∈ closedBall (0 : ℂ) (2 * ρ), ‖k w‖ ≤ C)
    (hd : ∀ s ∈ Icc (ρ - δ) ρ, ‖d s‖ ≤ M)
    (heq : ∀ t ∈ Ico (ρ - δ) ρ,
      ((t : ℂ) * (2 - (t : ℂ))) * deriv d t =
        (1 - (t : ℂ)) * d t - ∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * d s)
    {t : ℝ} (ht : t ∈ Ico (ρ - δ) ρ) :
    ‖deriv d t‖ ≤ (2 * (1 + C) / ρ) * M := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := by linarith [ht.2]
  have htglobal : t ∈ Icc (ρ / 2) ρ := ⟨by linarith [ht.1], ht.2.le⟩
  have hIraw : ‖∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * d s‖ ≤ C * M * |t - ρ| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hs' : s ∈ Ioc t ρ := by simpa only [uIoc_of_ge ht.2.le] using hs
    have hsJ : s ∈ Icc (ρ - δ) ρ := ⟨ht.1.trans hs'.1.le, hs'.2⟩
    have hsGlobal : s ∈ Icc (ρ / 2) ρ := ⟨by linarith [hsJ.1], hsJ.2⟩
    rw [norm_mul]
    exact mul_le_mul (hk _ (realVolterra_kernel_mem hρ.le hsGlobal htglobal))
      (hd s hsJ) (norm_nonneg _) hC
  have hlen : |t - ρ| ≤ 1 := by rw [abs_of_nonpos (by linarith [ht.2])]; linarith
  have hI : ‖∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * d s‖ ≤ C * M :=
    hIraw.trans (mul_le_of_le_one_right (mul_nonneg hC hM) hlen)
  have hcoef : ‖(1 : ℂ) - (t : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hterm : ‖(1 - (t : ℂ)) * d t‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans (hd t ⟨ht.1, ht.2.le⟩)
  have hden : ‖(t : ℂ) * (2 - (t : ℂ))‖ = t * (2 - t) := by
    have he : (t : ℂ) * (2 - (t : ℂ)) = ((t * (2 - t) : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg ht0.le (by linarith)
  have hn : t * (2 - t) * ‖deriv d t‖ ≤ (1 + C) * M := by
    calc
      t * (2 - t) * ‖deriv d t‖ =
          ‖(1 - (t : ℂ)) * d t - ∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * d s‖ := by
        rw [← hden, ← norm_mul, heq t ht]
      _ ≤ ‖(1 - (t : ℂ)) * d t‖ +
          ‖∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * d s‖ := norm_sub_le _ _
      _ ≤ M + C * M := add_le_add hterm hI
      _ = (1 + C) * M := by ring
  have hdenlow : ρ / 2 ≤ t * (2 - t) := by
    nlinarith [htglobal.1, mul_nonneg ht0.le (show 0 ≤ 1 - t by linarith)]
  have hlow : (ρ / 2) * ‖deriv d t‖ ≤ (1 + C) * M :=
    (mul_le_mul_of_nonneg_right hdenlow (norm_nonneg _)).trans hn
  calc
    ‖deriv d t‖ ≤ ((1 + C) * M) / (ρ / 2) :=
      (le_div_iff₀ (half_pos hρ)).mpr (by nlinarith)
    _ = (2 * (1 + C) / ρ) * M := by ring

/-- Two actual solutions with the same positive endpoint value agree on a neighborhood to its
left. The forcing is arbitrary and cancels from the two actual integral equations. -/
theorem realVolterra_local_uniqueness {ρ : ℝ} (hρ : 0 < ρ) (hρquarter : ρ < 1 / 4)
    {k : ℂ → ℂ} {F f g : ℝ → ℂ}
    (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hf : ContinuousOn f (Icc (ρ / 2) ρ))
    (hg : ContinuousOn g (Icc (ρ / 2) ρ))
    (hfd : DifferentiableOn ℝ f (Ioo (ρ / 2) ρ))
    (hgd : DifferentiableOn ℝ g (Ioo (ρ / 2) ρ))
    (hanchor : f ρ = g ρ)
    (hef : ∀ t ∈ Ioo (ρ / 2) ρ,
      (2 - (t : ℂ)) * ((t : ℂ) * deriv f t - (1 / 2 : ℂ) * f t) =
        F t - (∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * f s) - ((t : ℂ) / 2) * f t)
    (heg : ∀ t ∈ Ioo (ρ / 2) ρ,
      (2 - (t : ℂ)) * ((t : ℂ) * deriv g t - (1 / 2 : ℂ) * g t) =
        F t - (∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * g s) - ((t : ℂ) / 2) * g t) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ / 2 ∧ EqOn f g (Icc (ρ - δ) ρ) := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) (2 * ρ)).exists_bound_of_continuousOn hk
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hkbound : ∀ w ∈ closedBall (0 : ℂ) (2 * ρ), ‖k w‖ ≤ C :=
    fun w hw => (hC₀ w hw).trans (le_max_right _ _)
  let K := 2 * (1 + C) / ρ
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := min (ρ / 4) (1 / (2 * K))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ < ρ / 2 :=
    (min_le_left _ _).trans_lt (by linarith)
  have hδK : δ * K ≤ 1 / 2 := by
    have hh : δ * (2 * K) ≤ 1 :=
      (le_div_iff₀ (mul_pos (by norm_num) hK)).mp (min_le_right _ _)
    nlinarith
  let d : ℝ → ℂ := fun s => f s - g s
  have hanchorD : d ρ = 0 := sub_eq_zero.mpr hanchor
  have hsub : Icc (ρ - δ) ρ ⊆ Icc (ρ / 2) ρ := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hcont : ContinuousOn d (Icc (ρ - δ) ρ) := (hf.sub hg).mono hsub
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (ρ - δ) ρ).Nonempty from ⟨ρ, by constructor <;> linarith⟩) hcont.norm
  let M := ‖d x₀‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ s ∈ Icc (ρ - δ) ρ, ‖d s‖ ≤ M := fun s hs => hmax hs
  have hinner {t : ℝ} (ht : t ∈ Ico (ρ - δ) ρ) : t ∈ Ioo (ρ / 2) ρ :=
    ⟨by linarith [ht.1], ht.2⟩
  have hdeq : ∀ t ∈ Ico (ρ - δ) ρ,
      ((t : ℂ) * (2 - (t : ℂ))) * deriv d t =
        (1 - (t : ℂ)) * d t - ∫ s : ℝ in ρ..t, k ((s : ℂ) - (t : ℂ)) * d s := by
    intro t ht
    exact realVolterra_difference_equation hρ.le hk hf hg hfd hgd (hinner ht)
      (hef t (hinner ht)) (heg t (hinner ht))
  have hdiff (t : ℝ) (ht : t ∈ Ico (ρ - δ) ρ) : DifferentiableAt ℝ d t := by
    change DifferentiableAt ℝ (f - g) t
    exact ((hfd t (hinner ht)).differentiableAt (isOpen_Ioo.mem_nhds (hinner ht))).sub
      ((hgd t (hinner ht)).differentiableAt (isOpen_Ioo.mem_nhds (hinner ht)))
  have hderiv (t : ℝ) (ht : t ∈ Ico (ρ - δ) ρ) : ‖deriv d t‖ ≤ K * M :=
    realVolterra_deriv_bound hρ hρquarter hδ hδhalf hC hM hkbound hbound hdeq ht
  have hmean (y : ℝ) (hy : y ∈ Icc (ρ - δ) ρ) : ‖d y‖ ≤ (K * M) * (ρ - y) := by
    have hsubcc : Icc y ρ ⊆ Icc (ρ - δ) ρ := fun t ht => ⟨hy.1.trans ht.1, ht.2⟩
    have hsubco : Ico y ρ ⊆ Ico (ρ - δ) ρ := fun t ht => ⟨hy.1.trans ht.1, ht.2⟩
    have hh := norm_image_sub_le_of_norm_deriv_right_le_segment (f := d) (f' := deriv d)
      (hcont.mono hsubcc)
      (fun t ht => (hdiff t (hsubco ht)).hasDerivAt.hasDerivWithinAt)
      (fun t ht => hderiv t (hsubco ht)) ρ ⟨hy.2, le_rfl⟩
    simpa only [hanchorD, zero_sub, norm_neg] using hh
  have hmaxnorm : M ≤ (K * M) * δ :=
    (hmean x₀ hx₀).trans
      (mul_le_mul_of_nonneg_left (by linarith [hx₀.1]) (mul_nonneg hK.le hM))
  have hhalf : M ≤ (1 / 2) * M := by
    calc
      M ≤ (K * M) * δ := hmaxnorm
      _ = (δ * K) * M := by ring
      _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hδK hM
  have hMzero : M = 0 := by linarith
  refine ⟨δ, hδ, hδhalf, ?_⟩
  intro s hs
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [hMzero] using hbound s hs) (norm_nonneg _)

end WP.Analysis.PainleveBorel
