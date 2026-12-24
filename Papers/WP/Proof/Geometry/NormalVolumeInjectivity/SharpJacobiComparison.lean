module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! Sharp scalar Sturm comparison for the normal Jacobi equation. -/

public section

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

private theorem normalized_slope_limit {b : ℝ → ℝ} (hb : HasDerivAt b 1 0) (h0 : b 0 = 0) :
    Tendsto (fun t ↦ b t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa only [zero_add, h0, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
    hb.tendsto_slope_zero_right

private theorem normalized_ratio_limit {b c : ℝ → ℝ}
    (hb : HasDerivAt b 1 0) (hc : HasDerivAt c 1 0) (hb0 : b 0 = 0) (hc0 : c 0 = 0) :
    Tendsto (fun t ↦ b t / c t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := (normalized_slope_limit hb hb0).div (normalized_slope_limit hc hc0) one_ne_zero
  rw [div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_div_div_cancel_right₀ (ne_of_gt (show 0 < x from hx)) _ _

/-- A scalar Wronskian comparison with either sign. The field need only be
nonnegative in the open interval, so the statement applies at a first zero. -/
theorem jacobi_model_compare_signed {T d : ℝ} (hT : 0 < T)
    {b b' c c' κ kmodel : ℝ → ℝ}
    (hB : ∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t)
    (hB' : ∀ t ∈ Icc 0 T, HasDerivAt b' (-κ t * b t) t)
    (hC : ∀ t ∈ Icc 0 T, HasDerivAt c (c' t) t)
    (hC' : ∀ t ∈ Icc 0 T, HasDerivAt c' (-kmodel t * c t) t)
    (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hb1 : b' 0 = 1) (hc1 : c' 0 = 1)
    (hBpos : ∀ t ∈ Ioo 0 T, 0 ≤ b t) (hCpos : ∀ t ∈ Ioc 0 T, 0 < c t)
    (hSign : ∀ t ∈ Ioo 0 T, 0 ≤ d * (kmodel t - κ t)) :
    d * c T ≤ d * b T := by
  let W (t : ℝ) := d * (b' t * c t - b t * c' t)
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt W (d * (kmodel t - κ t) * b t * c t) t := by
    have hDer := (((hB' t ht).fun_mul (hC t ht)).sub ((hB t ht).fun_mul (hC' t ht))).const_mul d
    convert hDer using 1
    ring
  have hWMono : MonotoneOn W (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun t ht ↦ (hW t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hW t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo 0 T := by simpa only [interior_Icc] using ht
      rw [(hW t (interior_subset ht)).deriv]
      exact mul_nonneg (mul_nonneg (hSign t ht') (hBpos t ht')) (hCpos t ⟨ht'.1, ht'.2.le⟩).le
  have hW₀ : W 0 = 0 := by simp [W, hb0, hc0]
  let Q (t : ℝ) := d * (b t / c t)
  have hQ (t : ℝ) (ht : t ∈ Ioc 0 T) : HasDerivAt Q (W t / c t ^ 2) t := by
    have hDer := (((hB t ⟨ht.1.le, ht.2⟩).fun_div (hC t ⟨ht.1.le, ht.2⟩)
      (hCpos t ht).ne')).const_mul d
    convert hDer using 1
    simp only [W, mul_div_assoc]
  have hQMono : MonotoneOn Q (Ioc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 T)
    · exact fun t ht ↦ (hQ t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hQ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioc 0 T := interior_subset ht
      have hNonneg := hWMono (show 0 ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
        (show t ∈ Icc 0 T from ⟨ht'.1.le, ht'.2⟩) ht'.1.le
      rw [hW₀] at hNonneg
      rw [(hQ t ht').deriv]
      exact div_nonneg hNonneg (sq_nonneg _)
  have hb01 : HasDerivAt b 1 0 := hb1 ▸ hB 0 ⟨le_rfl, hT.le⟩
  have hc01 : HasDerivAt c 1 0 := hc1 ▸ hC 0 ⟨le_rfl, hT.le⟩
  have hLim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa only [Q, mul_one] using
      (tendsto_const_nhds (x := d)).mul (normalized_ratio_limit hb01 hc01 hb0 hc0)
  have hQle : d ≤ Q T := le_of_tendsto hLim (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with x hx hxT
    have hx' : x ∈ Ioc 0 T := ⟨hx, (show x < T from hxT).le⟩
    exact hQMono hx' ⟨hT, le_rfl⟩ hx'.2)
  have hCT := hCpos T ⟨hT, le_rfl⟩
  calc
    d * c T ≤ Q T * c T := mul_le_mul_of_nonneg_right hQle hCT.le
    _ = d * b T := by rw [show Q T = d * (b T / c T) from rfl, mul_assoc,
      div_mul_cancel₀ _ hCT.ne']

/-- Lower sine comparison up to the first potential conjugacy and upper
hyperbolic-sine comparison for the positive, unit-normalized scalar field. -/
theorem scalar_jacobi_sharp_comparison {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hRsmall : Real.sqrt K * R < Real.pi) {b b' κ : ℝ → ℝ}
    (hB : ∀ t ∈ Icc 0 R, HasDerivAt b (b' t) t)
    (hB' : ∀ t ∈ Icc 0 R, HasDerivAt b' (-κ t * b t) t)
    (hb0 : b 0 = 0) (hb1 : b' 0 = 1) (hκ : ∀ t ∈ Icc 0 R, |κ t| ≤ K)
    {t : ℝ} (ht : t ∈ Ioc 0 R) :
    0 < b t ∧
      Real.sin (Real.sqrt K * t) / Real.sqrt K ≤ b t ∧
      b t ≤ Real.sinh (Real.sqrt K * t) / Real.sqrt K := by
  let a := Real.sqrt K
  have ha : 0 < a := Real.sqrt_pos.mpr hK
  have ha₂ : a ^ 2 = K := Real.sq_sqrt hK.le
  let s (x : ℝ) := Real.sin (a * x) / a
  let s' (x : ℝ) := Real.cos (a * x)
  let h (x : ℝ) := Real.sinh (a * x) / a
  let h' (x : ℝ) := Real.cosh (a * x)
  have hAX (x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a
  have hS (x : ℝ) : HasDerivAt s (s' x) x := by
    have hD := ((Real.hasDerivAt_sin (a * x)).comp x (hAX x)).div_const a
    simpa only [s, s', Function.comp_apply, mul_div_cancel_right₀ _ ha.ne'] using hD
  have hS' (x : ℝ) : HasDerivAt s' (-K * s x) x := by
    have hD := (Real.hasDerivAt_cos (a * x)).comp x (hAX x)
    change HasDerivAt s' (-(Real.sin (a * x)) * a) x at hD
    convert hD using 1
    dsimp [s]
    rw [← ha₂]
    field_simp [ha.ne']
  have hH (x : ℝ) : HasDerivAt h (h' x) x := by
    have hD := ((Real.hasDerivAt_sinh (a * x)).comp x (hAX x)).div_const a
    simpa only [h, h', Function.comp_apply, mul_div_cancel_right₀ _ ha.ne'] using hD
  have hH' (x : ℝ) : HasDerivAt h' (-(-K) * h x) x := by
    have hD := (Real.hasDerivAt_cosh (a * x)).comp x (hAX x)
    change HasDerivAt h' (Real.sinh (a * x) * a) x at hD
    convert hD using 1
    dsimp [h]
    rw [← ha₂]
    field_simp [ha.ne']
  have hSpos (x : ℝ) (hx : x ∈ Ioc 0 R) : 0 < s x :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx.1)
      ((mul_le_mul_of_nonneg_left hx.2 ha.le).trans_lt hRsmall)) ha
  have hHpos (x : ℝ) (hx : 0 < x) : 0 < h x :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos ha hx)) ha
  have hB01 : HasDerivAt b 1 0 := hb1 ▸ hB 0 ⟨le_rfl, hR.le⟩
  have hSmallPos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < b x := by
    filter_upwards [(normalized_slope_limit hB01 hb0).eventually (Ioi_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with x hx hx0
    exact (div_pos_iff_of_pos_right (show 0 < x from hx0)).mp hx
  obtain ⟨ε, hε0, hεpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSmallPos
  have hCompareS (T : ℝ) (hT : T ∈ Ioc 0 R)
      (hBpos : ∀ x ∈ Ioo 0 T, 0 ≤ b x) : s T ≤ b T := by
    have hSub : Icc 0 T ⊆ Icc 0 R := Icc_subset_Icc_right hT.2
    have hCmp := jacobi_model_compare_signed (d := 1) (kmodel := fun _ ↦ K) hT.1
      (fun x hx ↦ hB x (hSub hx)) (fun x hx ↦ hB' x (hSub hx))
      (fun x _ ↦ hS x) (fun x _ ↦ hS' x)
      hb0 (by simp [s]) hb1 (by simp [s']) hBpos
      (fun x hx ↦ hSpos x ⟨hx.1, hx.2.trans hT.2⟩)
      (fun x hx ↦ by
        simp only [one_mul, sub_nonneg]
        exact (abs_le.mp (hκ x (hSub ⟨hx.1.le, hx.2.le⟩))).2)
    simpa only [one_mul] using hCmp
  have hBpos (T : ℝ) (hT : T ∈ Ioc 0 R) : 0 < b T := by
    by_contra! hNeg
    let c := min (ε / 2) T
    have hC0 : 0 < c := lt_min (half_pos hε0) hT.1
    have hCε : c < ε := (min_le_left _ _).trans_lt (half_lt_self hε0)
    let Z := Icc c T ∩ b ⁻¹' Iic 0
    have hBC : ContinuousOn b (Icc c T) := by
      intro x hx
      exact (hB x ⟨hC0.le.trans hx.1, hx.2.trans hT.2⟩).continuousAt.continuousWithinAt
    have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
      (hBC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨τ, hτ⟩ := hZ.exists_isLeast ⟨T, ⟨min_le_right _ _, le_rfl⟩, hNeg⟩
    have hτT : τ ∈ Ioc 0 R := ⟨hC0.trans_le hτ.1.1.1, hτ.1.1.2.trans hT.2⟩
    have hPosBefore (x : ℝ) (hx : x ∈ Ioo 0 τ) : 0 ≤ b x := by
      by_cases hxC : x < c
      · exact (hεpos ⟨hx.1, hxC.trans hCε⟩).le
      · by_contra! hxB
        exact hx.2.not_ge (hτ.2 ⟨⟨le_of_not_gt hxC, hx.2.le.trans hτ.1.1.2⟩, hxB.le⟩)
    have hSin := hSpos τ hτT
    have hNonpos : b τ ≤ 0 := hτ.1.2
    exact hSin.not_ge ((hCompareS τ hτT hPosBefore).trans hNonpos)
  have hSub : Icc 0 t ⊆ Icc 0 R := Icc_subset_Icc_right ht.2
  have hCmp := jacobi_model_compare_signed (d := -1) (kmodel := fun _ ↦ -K) ht.1
    (fun x hx ↦ hB x (hSub hx)) (fun x hx ↦ hB' x (hSub hx))
    (fun x _ ↦ hH x) (fun x _ ↦ hH' x)
    hb0 (by simp [h]) hb1 (by simp [h'])
    (fun x hx ↦ (hBpos x ⟨hx.1, hx.2.le.trans ht.2⟩).le)
    (fun x hx ↦ hHpos x hx.1)
    (fun x hx ↦ by
      have hn := (abs_le.mp (hκ x (hSub ⟨hx.1.le, hx.2.le⟩))).1
      linarith)
  refine ⟨hBpos t ht, hCompareS t ht (fun x hx ↦ (hBpos x ⟨hx.1, hx.2.le.trans ht.2⟩).le), ?_⟩
  simpa only [neg_one_mul, neg_le_neg_iff] using hCmp

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
