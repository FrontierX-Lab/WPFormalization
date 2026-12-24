module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Thickening

/-! Squared-integral translation and compact smooth approximation on the real coordinate plane. -/

@[expose] public section

noncomputable section

section

set_option autoImplicit false
open MeasureTheory Set
open scoped Topology ENNReal

namespace WP.V5.Spectral.NormalWeakH1

local notation "Plane" => ℝ × ℝ

private theorem continuous_compact_translation_sq
    {g : Plane → ℝ} (hgc : Continuous g) (hgk : HasCompactSupport g)
    (hgi : MemLp g 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Plane, ‖t‖ < δ →
      (∫ x, (g (x - t) - g x) ^ 2) < ε := by
  obtain ⟨R, hR⟩ := hgk.isBounded.subset_closedBall (0 : Plane)
  let K := Metric.closedBall (0 : Plane) (R + 1)
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hKf : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let m := (volume : Measure Plane).real K
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let η := min 1 (ε / (m + 1))
  have hη : 0 < η := lt_min one_pos (div_pos hε (by linarith))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / (m + 1) := min_le_right _ _
  obtain ⟨δ, hδ, hDist⟩ :=
    Metric.uniformContinuous_iff.mp (hgk.uniformContinuous_of_continuous hgc) η hη
  refine ⟨min 1 δ, lt_min one_pos hδ, fun t ht => ?_⟩
  have ht₁ := (lt_min_iff.mp ht).1
  have htδ := (lt_min_iff.mp ht).2
  have hPoint (x : Plane) :
      (g (x - t) - g x)^2 ≤ K.indicator (fun _ => η) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hxt : dist (x - t) x < δ := by
        simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using htδ
      have hd : |g (x - t) - g x| ≤ η := by
        simpa only [Real.dist_eq] using (hDist hxt).le
      calc
        _ = |g (x - t) - g x| ^ 2 := (sq_abs _).symm
        _ ≤ η ^ 2 := (sq_le_sq₀ (abs_nonneg _) hη.le).2 hd
        _ ≤ η := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
    · rw [indicator_of_notMem hx]
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx ((Metric.mem_closedBall.mp (hR h)).trans (le_add_of_nonneg_right zero_le_one))
      have hgt : g (x - t) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        apply hx
        have hr := Metric.mem_closedBall.mp (hR h)
        simp only [dist_zero_right] at hr
        change dist x 0 ≤ R + 1
        rw [dist_zero_right]
        have hnorm := norm_add_le (x - t) t
        rw [sub_add_cancel] at hnorm
        linarith
      simp [hgx, hgt]
  have : (volume : Measure Plane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hShift := hgi.comp_measurePreserving (measurePreserving_sub_right volume t)
  calc
    _ ≤ ∫ x, K.indicator (fun _ => η) x :=
      integral_mono (hShift.sub hgi).integrable_sq
        ((integrableOn_const hKf.ne).integrable_indicator hKm) hPoint
    _ = m * η := by rw [integral_indicator_const _ hKm]; rfl
    _ < ε := by
      have hmul : (m + 1) * η ≤ ε := by
        simpa only [mul_comm (m + 1) η] using
          (le_div_iff₀ (show 0 < m + 1 by linarith)).mp hηε
      nlinarith only [hmul, hη]

/-- Translation is continuous in the exact Lebesgue L² norm. -/
theorem integral_sq_sub_translation_lt {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : Plane, ‖t‖ < δ →
      (∫ x, (f (x - t) - f x) ^ 2) < ε := by
  have : (volume : Measure Plane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hfp : MemLp f (ENNReal.ofReal (2 : ℝ)) volume := by simpa using hf
  obtain ⟨g, hgk, hfg, hgc, hgip⟩ := hfp.exists_hasCompactSupport_integral_rpow_sub_le
    (p := 2) (by norm_num) (show 0 < ε / 10 by linarith)
  have hgi : MemLp g 2 volume := by simpa using hgip
  have hfg' : (∫ x, (f x - g x) ^ 2) ≤ ε / 10 := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hfg
  obtain ⟨δ, hδ, hShift⟩ :=
    continuous_compact_translation_sq hgc hgk hgi (show 0 < ε / 10 by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hf' := hf.comp_measurePreserving (measurePreserving_sub_right volume t)
  have hg' := hgi.comp_measurePreserving (measurePreserving_sub_right volume t)
  have h₁ : Integrable (fun x ↦ (f x - g x)^2) volume := (hf.sub hgi).integrable_sq
  have h₂ : Integrable (fun x ↦ (g (x - t) - g x)^2) volume := (hg'.sub hgi).integrable_sq
  have h₃ : Integrable (fun x ↦ (f (x - t) - g (x - t))^2) volume := h₁.comp_sub_right t
  calc
    _ ≤ ∫ x, 3 * ((f (x - t) - g (x - t))^2 + ((g (x - t) - g x)^2 + (f x - g x)^2)) := by
      apply integral_mono (hf'.sub hf).integrable_sq ((h₃.add (h₂.add h₁)).const_mul 3)
      intro x
      change (f (x - t) - f x)^2 ≤
        3 * ((f (x - t) - g (x - t))^2 + ((g (x - t) - g x)^2 + (f x - g x)^2))
      nlinarith only [sq_nonneg ((f (x - t) - g (x - t)) - (g (x - t) - g x)),
        sq_nonneg ((f (x - t) - g (x - t)) + (f x - g x)),
        sq_nonneg ((g (x - t) - g x) + (f x - g x))]
    _ = 3 * ((∫ x, (f x - g x)^2) + ((∫ x, (g (x - t) - g x)^2) + ∫ x, (f x - g x)^2)) := by
      have hAdd := integral_add h₃ (h₂.add h₁)
      simp only [Pi.add_apply] at hAdd
      rw [integral_const_mul, hAdd, integral_add h₂ h₁,
        integral_sub_right_eq_self (μ := volume) (fun x ↦ (f x - g x)^2) t]
    _ < ε := by linarith only [hfg', hShift t ht, hε]

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal Topology

namespace WP.V5.Spectral.NormalWeakH1

local notation "Plane" => ℝ × ℝ
local notation "μ₀" => (volume : Measure Plane)

private theorem planeHaar : (μ₀).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Ordinary averaging of translated values, using the same Lebesgue kernel in every component. -/
def realPlaneMollify (k f : Plane → ℝ) : Plane → ℝ :=
  k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ₀] f

theorem realPlaneMollify_contDiff {k f : Plane → ℝ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) (hf : MemLp f 2 μ₀) :
    ContDiff ℝ (⊤ : ℕ∞) (realPlaneMollify k f) := by
  have := planeHaar
  rw [realPlaneMollify, ← convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)]
  exact hkc.contDiff_convolution_right _ (hf.locallyIntegrable (by norm_num)) hk

/-- A normalized nonnegative kernel averages local L² translation errors. -/
theorem realPlaneMollify_sq_sub_le {k f : Plane → ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k) (hk₀ : ∀ t, 0 ≤ k t)
    (hk₁ : ∫ t, k t = 1) (hf : MemLp f 2 μ₀)
    {δ ε : ℝ} (hSupp : support k ⊆ Metric.ball 0 δ)
    (hShift : ∀ t : Plane, ‖t‖ < δ → (∫ x, (f (x - t) - f x)^2) ≤ ε) :
    MemLp (realPlaneMollify k f) 2 μ₀ ∧
      (∫ x, (realPlaneMollify k f x - f x)^2) ≤ ε := by
  have := planeHaar
  let μ := (μ₀).withDensity fun t ↦ ENNReal.ofReal (k t)
  have hki := hk.integrable_of_hasCompactSupport (μ := μ₀) hkc
  have hkm := hk.measurable.ennreal_ofReal
  have hProb : IsProbabilityMeasure μ := ⟨by
    rw [show μ univ = ∫⁻ t, ENNReal.ofReal (k t) by simp [μ, withDensity_apply]]
    rw [← ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ hk₀), hk₁]
    simp⟩
  have hμInt (g : Plane → ℝ) : (∫ t, g t ∂μ) = ∫ t, k t * g t := by
    simpa only [μ, ENNReal.toReal_ofReal (hk₀ _), smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul
        (μ := μ₀) hkm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g
  obtain ⟨C, hC⟩ := hkc.exists_bound_of_continuous hk
  have hdom : μ ≤ ENNReal.ofReal C • μ₀ := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun t ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hC t)))
  let D (x t : Plane) := f (x - t) - f x
  have hPoint (x : Plane) :
      (realPlaneMollify k f x - f x)^2 ≤ ∫ t, D x t ^ 2 ∂μ := by
    have hMap : MeasurePreserving (fun t ↦ x - t) μ₀ μ₀ := by
      simpa only [Function.comp_def, sub_eq_add_neg, add_comm x] using
        (measurePreserving_add_right μ₀ x).comp ((μ₀).measurePreserving_neg)
    have hF : MemLp (fun t ↦ f (x - t)) 2 μ :=
      (hf.comp_measurePreserving hMap).of_measure_le_smul ENNReal.ofReal_ne_top hdom
    have hD : MemLp (D x) 2 μ := hF.sub (memLp_const (f x))
    have hMean : (∫ t, D x t ∂μ) = realPlaneMollify k f x - f x := by
      change (∫ t, f (x - t) - f x ∂μ) = _
      rw [integral_sub (hF.integrable (by norm_num)) (integrable_const _), integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hμInt]
      rfl
    have hVar := ProbabilityTheory.variance_nonneg (X := D x) μ
    rw [ProbabilityTheory.variance_eq_sub hD, hMean] at hVar
    exact sub_nonneg.mp hVar
  have hFst : MeasurePreserving (Prod.fst : Plane × Plane → Plane) ((μ₀).prod μ) μ₀ :=
    ⟨measurable_fst, by simp [Measure.map_fst_prod]⟩
  have hFstLp := hf.comp_measurePreserving hFst
  have hSub := measurePreserving_sub_prod (μ := μ₀) (ν := μ)
  have hShiftLp := hFstLp.comp_measurePreserving hSub
  have hProd : Integrable (fun p : Plane × Plane ↦ D p.1 p.2 ^ 2) ((μ₀).prod μ) :=
    (hShiftLp.sub hFstLp).integrable_sq
  have hSmooth : Continuous (realPlaneMollify k f) := by
    rw [realPlaneMollify, ← convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)]
    exact hkc.continuous_convolution_right _ (hf.locallyIntegrable (by norm_num)) hk
  have hMeas := hSmooth.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have hDiff : Integrable (fun x ↦ (realPlaneMollify k f x - f x)^2) μ₀ := by
    refine hProd.integral_prod_left.mono' (hMeas.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hPoint x
  have hLp : MemLp (realPlaneMollify k f - f) 2 μ₀ := by
    apply (memLp_two_iff_integrable_sq_norm hMeas).2
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hDiff
  refine ⟨by simpa using hLp.add hf, ?_⟩
  calc
    _ ≤ ∫ x, ∫ t, D x t ^ 2 ∂μ := integral_mono hDiff hProd.integral_prod_left hPoint
    _ = ∫ t, (∫ x, D x t ^ 2) ∂μ := integral_integral_swap hProd
    _ = ∫ t, k t * (∫ x, D x t ^ 2) := hμInt _
    _ ≤ ∫ t, k t * ε := by
      have hL : Integrable (fun t ↦ k t * (∫ x, D x t ^ 2)) μ₀ := by
        have hSwap : Integrable (fun t ↦ ∫ x, D x t ^ 2) μ :=
          hProd.swap.integral_prod_left
        simpa only [Pi.smul_apply, ENNReal.toReal_ofReal (hk₀ _), smul_eq_mul] using
          (integrable_withDensity_iff_integrable_smul' (μ := μ₀)
            (g := fun t ↦ ∫ x, D x t ^ 2) hkm
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1 hSwap
      apply integral_mono hL (hki.mul_const ε)
      intro t
      by_cases ht : t ∈ support k
      · exact mul_le_mul_of_nonneg_left
          (hShift t (by simpa only [Metric.mem_ball, dist_zero_right] using hSupp ht)) (hk₀ t)
      · simp [notMem_support.mp ht]
    _ = ε := by rw [integral_mul_const, hk₁, one_mul]

/-- One compact smooth kernel approximates any finite family simultaneously, with
arbitrarily small kernel support. -/
theorem exists_realPlaneMollify_sq_approximation {ι : Type*} [Finite ι]
    (f : ι → Plane → ℝ) (hf : ∀ i, MemLp (f i) 2 μ₀)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ k : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) k ∧ HasCompactSupport k ∧
      tsupport k ⊆ Metric.ball 0 ρ ∧
      ∀ i, MemLp (realPlaneMollify k (f i)) 2 μ₀ ∧
        (∫ x, (realPlaneMollify k (f i) x - f i x)^2) < ε := by
  have := planeHaar
  obtain ⟨r, hr, hShr⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ i t, ‖t‖ < r → (∫ x, (f i (x - t) - f i x)^2) ≤ ε / 2 := by
    classical
    choose δ hδ h using fun i ↦ integral_sq_sub_translation_lt (hf i) (half_pos hε)
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i ↦ hι.elim i⟩
    · let _ := Fintype.ofFinite ι
      let r := Finset.univ.inf' Finset.univ_nonempty δ
      refine ⟨r, (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun i _ ↦ hδ i), ?_⟩
      exact fun i t ht ↦ (h i t (ht.trans_le (Finset.inf'_le δ (Finset.mem_univ i)))).le
  let s := min r ρ
  have hs : 0 < s := lt_min hr hρ
  let b : ContDiffBump (0 : Plane) :=
    ⟨s / 4, s / 2, by positivity, by linarith⟩
  let k := b.normed μ₀
  have hks : tsupport k ⊆ Metric.closedBall 0 (s / 2) := by
    rw [tsupport, b.support_normed_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hkr : support k ⊆ Metric.ball 0 r :=
    (subset_tsupport k).trans (hks.trans (Metric.closedBall_subset_ball
      (lt_of_lt_of_le (half_lt_self hs) (min_le_left r ρ))))
  have hk := b.contDiff_normed (μ := μ₀) (n := (⊤ : ℕ∞))
  refine ⟨k, hk, b.hasCompactSupport_normed, hks.trans (Metric.closedBall_subset_ball
    (lt_of_lt_of_le (half_lt_self hs) (min_le_right r ρ))), fun i ↦ ?_⟩
  obtain ⟨hLp, hBound⟩ := realPlaneMollify_sq_sub_le hk.continuous
    b.hasCompactSupport_normed (b.nonneg_normed (μ := μ₀)) b.integral_normed (hf i)
    hkr (hShr i)
  exact ⟨hLp, hBound.trans_lt (half_lt_self hε)⟩

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function MeasureTheory Set
open scoped Convolution ENNReal Pointwise Topology

namespace WP.V5.Spectral.NormalWeakH1

local notation "Plane" => ℝ × ℝ

theorem memLp_mul_of_locally_square_integrable_on_support {K : Set Plane}
    (hK : IsCompact K) {f q : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) (hq : Continuous q)
    (hs : tsupport q ⊆ K) :
    MemLp (fun p ↦ f p * q p) 2 volume := by
  have hqc : HasCompactSupport q := hK.of_isClosed_subset (isClosed_tsupport q) hs
  obtain ⟨C, hC⟩ := hqc.exists_bound_of_continuous hq
  have hL : MemLp (fun p ↦ f p * q p) 2 (volume.restrict K) :=
    hf.of_le_mul (hf.aestronglyMeasurable.mul hq.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by rw [norm_mul, mul_comm ‖f p‖]; gcongr; exact hC p)
  have hEq : K.indicator (fun p ↦ f p * q p) = fun p ↦ f p * q p := by
    funext p
    by_cases hp : p ∈ K
    · exact indicator_of_mem hp _
    · have hqZero : q p = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hs h))
      simp [hp, hqZero]
  rw [← hEq]
  exact (memLp_indicator_iff_restrict hK.measurableSet).2 hL

/-- Taking the convolution with a kernel supported in a small ball enlarges
the topological support by at most that ball's radius. -/
theorem tsupport_realPlaneMollify_subset_cthickening {k f : Plane → ℝ}
    (hkc : HasCompactSupport k) (hfc : HasCompactSupport f)
    {r : ℝ} (hk : tsupport k ⊆ Metric.ball 0 r) :
    HasCompactSupport (realPlaneMollify k f) ∧
      tsupport (realPlaneMollify k f) ⊆ Metric.cthickening r (tsupport f) := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let K := (fun q : Plane × Plane ↦ q.1 + q.2) '' (tsupport k ×ˢ tsupport f)
  have hK : IsCompact K := (hkc.prod hfc).image (continuous_fst.add continuous_snd)
  have hSupp : support (realPlaneMollify k f) ⊆ K := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Set.mem_add.mp (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := (volume : Measure Plane)) (f := k) (g := f) hx)
    exact ⟨(a, b), ⟨subset_tsupport k ha, subset_tsupport f hb⟩, rfl⟩
  have hT : tsupport (realPlaneMollify k f) ⊆ K :=
    closure_minimal hSupp hK.isClosed
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport (realPlaneMollify k f)) hT, hT.trans ?_⟩
  rintro x ⟨⟨a, b⟩, hab, rfl⟩
  refine Metric.mem_cthickening_of_dist_le (a + b) b r (tsupport f) hab.2 ?_
  simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using
    (Metric.mem_ball.mp (hk hab.1)).le

end WP.V5.Spectral.NormalWeakH1

end
