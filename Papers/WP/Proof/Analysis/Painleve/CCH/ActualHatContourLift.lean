import Papers.WP.Proof.Analysis.Painleve.CCH.Note9RootSeparation
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactPieceVariationFTC

/-! The literal Corollary 10(ii) hat contour.  Its sheet is calibrated on the
right side, not selected from a desired period normalization. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveActualHat
open Complex Set Filter Metric MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNote9FullDomain PainleveOriginalContour PainleveCardano
open scoped Topology

def hatVertex : Fin 9 → ℂ := ![-1, -1 - 6 * I, -6 * I, 6 - 6 * I,
  6 + 6 * I, 6 * I, -6 + 6 * I, -6, -1]
def hatCoordinate (i : Fin 8) (t : ℝ) : ℂ :=
  hatVertex i.castSucc + (t : ℂ) * (hatVertex i.succ - hatVertex i.castSucc)
def hatVelocity (i : Fin 8) : ℂ := hatVertex i.succ - hatVertex i.castSucc
def hatMultiplier : Fin 8 → ℂ := ![-1, -1, -I, 1, I, -1, -1, -1]
def hatRotation : Fin 8 → ℂ := ![1, 1, -1, 1, -1, 1, 1, 1]
def hatRadicand (i : Fin 8) (s : ℂ) (t : ℝ) : ℂ :=
  hatRotation i * nativeCubic (hatCoordinate i t) s
def hatRoot (i : Fin 8) (s : ℂ) (t : ℝ) : ℂ :=
  hatMultiplier i * sqrt (hatRadicand i s t)

lemma hatCoordinate_endpoints (i : Fin 8) :
    hatCoordinate i 0 = hatVertex i.castSucc ∧ hatCoordinate i 1 = hatVertex i.succ := by
  simp [hatCoordinate]
lemma hatCoordinate_hasDerivAt (i : Fin 8) (t : ℝ) :
    HasDerivAt (hatCoordinate i) (hatVelocity i) t := by
  convert (((hasDerivAt_id t).ofReal_comp).mul_const
    (hatVertex i.succ - hatVertex i.castSucc)).const_add (hatVertex i.castSucc) using 1 <;>
    first | rfl | simp [hatVelocity]

lemma hatCoordinate_continuous (i : Fin 8) : Continuous (hatCoordinate i) :=
  continuous_iff_continuousAt.mpr fun t => (hatCoordinate_hasDerivAt i t).continuousAt
lemma hatRoot_square (i : Fin 8) (s : ℂ) (t : ℝ) :
    hatRoot i s t ^ 2 = nativeCubic (hatCoordinate i t) s := by
  rw [hatRoot, mul_pow, lowerSqrt_square, hatRadicand]
  fin_cases i <;> norm_num [hatMultiplier, hatRotation, mul_pow, I_sq]

lemma nativeCubic_re_components (u s : ℂ) :
    (nativeCubic u s).re = u.re ^ 3 / 3 + u.re ^ 2 -
      (u.re + 1) * u.im ^ 2 + s.re := by
  simp [nativeCubic, pow_succ, mul_re, mul_im]
  ring

private lemma parameter_component_bounds {s : ℂ} (hs : s ∈ note9FullDomain) :
    -(21 / 4 : ℝ) < s.re ∧ s.re < 21 / 4 ∧ 0 < s.im ∧ s.im < 21 / 4 := by
  have hr := abs_le.mp (abs_re_le_norm s)
  have hi := (abs_le.mp (abs_im_le_norm s)).2
  exact ⟨by linarith [hs.2], by linarith [hs.2], hs.1, by linarith [hs.2]⟩

private lemma hat_left_vertical_slit {s u : ℂ} (hs : s ∈ note9FullDomain)
    (hx : u.re = -1) (hy : u.im ∈ Icc (-6 : ℝ) 0) :
    nativeCubic u s ∈ slitPlane := by
  apply Or.inr
  have he := nativeCubic_im_components u s
  rw [hx] at he
  have hcube : u.im * (-(1 : ℝ) - u.im ^ 2 / 3) ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos hy.2 (by nlinarith [sq_nonneg u.im])
  have hp : 0 < (nativeCubic u s).im := by nlinarith [hs.1]
  exact hp.ne'

private lemma hat_bottom_left_slit {s u : ℂ} (hs : s ∈ note9FullDomain)
    (hx : u.re ∈ Icc (-1 : ℝ) 0) (hy : u.im = -6) :
    nativeCubic u s ∈ slitPlane := by
  apply Or.inr
  have he := nativeCubic_im_components u s
  rw [hy] at he
  have hq : u.re * (u.re + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.2 (by linarith [hx.1])
  have hp : 0 < (nativeCubic u s).im := by nlinarith [hs.1]
  exact hp.ne'

private lemma hat_horizontal_right_slit {s u : ℂ} (hs : s ∈ note9FullDomain)
    (hx : u.re ∈ Icc (0 : ℝ) 6) (hy : u.im ^ 2 = 36) :
    -nativeCubic u s ∈ slitPlane := by
  apply Or.inl
  have he := nativeCubic_re_components u s
  rw [hy] at he
  have hq := mul_nonneg (sq_nonneg u.re) (sub_nonneg.mpr hx.2)
  have hl := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hb := parameter_component_bounds hs
  simp only [neg_re]
  nlinarith

private lemma hat_right_vertical_slit {s u : ℂ} (hs : s ∈ note9FullDomain)
    (hx : u.re = 6) (hy : u.im ∈ Icc (-6 : ℝ) 6) :
    nativeCubic u s ∈ slitPlane := by
  have he := nativeCubic_re_components u s
  have hi := nativeCubic_im_components u s
  rw [hx] at he hi
  have hb := parameter_component_bounds hs
  have hsq : u.im ^ 2 ≤ 36 := by
    nlinarith [mul_nonneg (show 0 ≤ u.im + 6 by linarith [hy.1])
      (show 0 ≤ 6 - u.im by linarith [hy.2])]
  by_cases hlow : u.im < -1
  · apply Or.inr
    have hh := mul_nonpos_of_nonpos_of_nonneg (show u.im ≤ 0 by linarith)
      (show 0 ≤ 36 - u.im ^ 2 by linarith)
    have hn : (nativeCubic u s).im < 0 := by nlinarith
    exact hn.ne
  by_cases hhigh : 1 < u.im
  · apply Or.inr
    have hh := mul_nonneg (show 0 ≤ u.im by linarith) (show 0 ≤ 36 - u.im ^ 2 by linarith)
    have hn : 0 < (nativeCubic u s).im := by nlinarith
    exact hn.ne'
  · apply Or.inl
    have hsmall : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u.im + 1), sq_nonneg (u.im - 1)]
    nlinarith

private lemma hat_top_left_slit {s u : ℂ} (hs : s ∈ note9FullDomain)
    (hx : u.re ∈ Icc (-6 : ℝ) 0) (hy : u.im = 6) :
    nativeCubic u s ∈ slitPlane := by
  have he := nativeCubic_re_components u s
  have hi := nativeCubic_im_components u s
  rw [hy] at he hi
  have hb := parameter_component_bounds hs
  by_cases hleft : u.re ≤ -3
  · apply Or.inl
    have hx2 : u.re ^ 2 ≤ 36 := by
      nlinarith [mul_nonneg (show 0 ≤ u.re + 6 by linarith [hx.1])
        (show 0 ≤ 6 - u.re by linarith [hx.2])]
    have hh := mul_nonneg (show 0 ≤ -u.re by linarith [hx.2])
      (show 0 ≤ 36 - u.re ^ 2 by linarith)
    nlinarith [sq_nonneg u.re]
  · apply Or.inr
    have hh := mul_nonpos_of_nonpos_of_nonneg hx.2 (show 0 ≤ u.re + 3 by linarith)
    have hn : (nativeCubic u s).im < 0 := by nlinarith
    exact hn.ne

private lemma hat_left_and_real_slit {s u : ℂ} (hs : s ∈ note9FullDomain)
    (h : (u.re = -6 ∧ u.im ∈ Icc (0 : ℝ) 6) ∨ u.im = 0) :
    nativeCubic u s ∈ slitPlane := by
  apply Or.inr
  have hi := nativeCubic_im_components u s
  rcases h with ⟨hx, hy⟩ | hy
  · rw [hx] at hi
    have hsq : u.im ^ 2 ≤ 36 := by
      nlinarith [mul_nonneg hy.1 (show 0 ≤ 6 - u.im by linarith [hy.2])]
    have hh := mul_nonneg hy.1 (show 0 ≤ 24 - u.im ^ 2 / 3 by linarith)
    have hp : 0 < (nativeCubic u s).im := by nlinarith [hs.1]
    exact hp.ne'
  · rw [hy] at hi
    have hh : (nativeCubic u s).im = s.im := by simpa using hi
    rw [hh]
    exact hs.1.ne'

/-- Every actual radicand avoids its declared principal-sqrt cut on the full domain. -/
lemma hatRadicand_slit (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : hatRadicand i s t ∈ slitPlane := by
  fin_cases i
  · suffices h : nativeCubic (hatCoordinate 0 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_left_vertical_slit hs <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    constructor <;> linarith [ht.1, ht.2]
  · suffices h : nativeCubic (hatCoordinate 1 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_bottom_left_slit hs <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    constructor <;> linarith [ht.1, ht.2]
  · suffices h : -nativeCubic (hatCoordinate 2 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_horizontal_right_slit hs <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    constructor <;> linarith [ht.1, ht.2]
  · suffices h : nativeCubic (hatCoordinate 3 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_right_vertical_slit hs <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    constructor <;> linarith [ht.1, ht.2]
  · suffices h : -nativeCubic (hatCoordinate 4 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_horizontal_right_slit hs <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    constructor <;> linarith [ht.1, ht.2]
  · suffices h : nativeCubic (hatCoordinate 5 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_top_left_slit hs <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    constructor <;> linarith [ht.1, ht.2]
  · suffices h : nativeCubic (hatCoordinate 6 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_left_and_real_slit hs
    left
    norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    constructor <;> linarith [ht.1, ht.2]
  · suffices h : nativeCubic (hatCoordinate 7 t) s ∈ slitPlane by
      simpa [hatRadicand, hatRotation] using h
    apply hat_left_and_real_slit hs
    right
    norm_num [hatCoordinate, hatVertex, mul_re, mul_im]

lemma hatRoot_ne_zero (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : hatRoot i s t ≠ 0 := by
  intro he
  have hh := hatRoot_square i s t
  rw [he, zero_pow (by norm_num)] at hh
  have hcut := hatRadicand_slit i hs ht
  rw [hatRadicand, ← hh, mul_zero] at hcut
  simp [Complex.slitPlane] at hcut

lemma hatRoot_joint_continuous (i : Fin 8) :
    ContinuousOn (fun p : ℂ × ℝ => hatRoot i p.1 p.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun p : ℂ × ℝ => hatRadicand i p.1 p.2) := by
    unfold hatRadicand nativeCubic hatCoordinate
    fun_prop
  exact continuousOn_const.mul (Complex.continuousOn_sqrt.comp hc.continuousOn
    (fun p hp => hatRadicand_slit i hp.1 hp.2))

lemma hatRoot_parameter_analytic (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticAt ℂ (fun q => hatRoot i q t) s := by
  have hc : AnalyticAt ℂ (fun q => hatRadicand i q t) s := by
    unfold hatRadicand nativeCubic
    fun_prop
  exact analyticAt_const.mul
    ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
      (hatRadicand_slit i hs ht)).comp (f := fun q => hatRadicand i q t) hc)

lemma eq_of_square_of_re_pos {r q : ℂ} (hs : r ^ 2 = q ^ 2)
    (hr : 0 < r.re) (hq : 0 < q.re) : r = q := by
  rcases eq_or_eq_neg_of_sq_eq_sq r q hs with he | he
  · exact he
  · have hh := congrArg Complex.re he
    simp only [neg_re] at hh
    linarith

lemma sqrt_re_pos_of_im_ne {z : ℂ} (hz : z.im ≠ 0) : 0 < (sqrt z).re := by
  have hr := lowerSqrt_re_nonneg z
  have he := lowerSqrt_product_im z
  by_contra! hn
  have hh : (sqrt z).re = 0 := le_antisymm hn hr
  rw [hh, mul_zero, zero_mul] at he
  exact hz he.symm

lemma sqrt_im_neg_of_im_neg {z : ℂ} (hz : z.im < 0) : (sqrt z).im < 0 := by
  have hr := sqrt_re_pos_of_im_ne hz.ne
  have he := lowerSqrt_product_im z
  by_contra! hn
  nlinarith [mul_nonneg hr.le hn]

lemma sqrt_neg_upper {z : ℂ} (hz : 0 < z.im) : sqrt (-z) = -I * sqrt z := by
  apply eq_of_square_of_re_pos
  · rw [mul_pow, lowerSqrt_square, lowerSqrt_square]
    norm_num
  · exact sqrt_re_pos_of_im_ne (by simpa using hz.ne' )
  · simpa using lowerSqrt_im_pos_of_im_pos hz

lemma sqrt_neg_lower {z : ℂ} (hz : z.im < 0) : sqrt (-z) = I * sqrt z := by
  apply eq_of_square_of_re_pos
  · rw [mul_pow, lowerSqrt_square, lowerSqrt_square]
    norm_num
  · exact sqrt_re_pos_of_im_ne (by simpa using hz.ne)
  · simpa using neg_pos.mpr (sqrt_im_neg_of_im_neg hz)

lemma hatRoot_joins {s : ℂ} (hs : s ∈ note9FullDomain) (i : Fin 7) :
    hatRoot i.castSucc s 1 = hatRoot i.succ s 0 := by
  have hb := parameter_component_bounds hs
  have hbot : 0 < (nativeCubic (-(6 * I)) s).im := by
    norm_num [nativeCubic, pow_succ, mul_re, mul_im]
    linarith [hs.1]
  have hbr : (nativeCubic (6 - 6 * I) s).im < 0 := by
    norm_num [nativeCubic, pow_succ, mul_re, mul_im]
    linarith [hb.2.2.2]
  have htr : 0 < (nativeCubic (6 + 6 * I) s).im := by
    norm_num [nativeCubic, pow_succ, mul_re, mul_im]
    linarith [hs.1]
  have htop : (nativeCubic (6 * I) s).im < 0 := by
    norm_num [nativeCubic, pow_succ, mul_re, mul_im]
    linarith [hb.2.2.2]
  fin_cases i <;>
    simp only [hatRoot, hatRadicand, (hatCoordinate_endpoints _).1,
      (hatCoordinate_endpoints _).2] <;>
    norm_num [hatMultiplier, hatRotation, hatVertex]
  · rw [sqrt_neg_upper hbot]
    ring_nf
    norm_num
  · rw [sqrt_neg_lower hbr]
    ring_nf
    norm_num
  · rw [sqrt_neg_upper htr]
    ring_nf
    norm_num
  · rw [sqrt_neg_lower htop]
    ring_nf
    norm_num

lemma hatRoot_closed (s : ℂ) : hatRoot 7 s 1 = hatRoot 0 s 0 := by
  norm_num [hatRoot, hatRadicand, hatMultiplier, hatRotation,
    (hatCoordinate_endpoints _).1, (hatCoordinate_endpoints _).2, hatVertex]

/-- The positive sheet at the literal right-side calibration point u=6. -/
lemma hatRoot_right_calibration (s : ℂ) : hatRoot 3 s (1 / 2) = sqrt (108 + s) := by
  norm_num [hatRoot, hatRadicand, hatMultiplier, hatRotation, hatCoordinate,
    hatVertex, nativeCubic]
  congr 1
  ring

lemma hatRoot_base_calibration (s : ℂ) : hatRoot 0 s 0 = -sqrt (2 / 3 + s) := by
  norm_num [hatRoot, hatRadicand, hatMultiplier, hatRotation,
    (hatCoordinate_endpoints _).1, hatVertex, nativeCubic]

lemma hatRoot_parameter_hasDerivAt (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => hatRoot i q t) (1 / (2 * hatRoot i s t)) s := by
  have hr := (hatRoot_parameter_analytic i hs ht).differentiableAt.hasDerivAt
  have hp : HasDerivAt (fun q => nativeCubic (hatCoordinate i t) q) 1 s := by
    unfold nativeCubic
    exact (hasDerivAt_id s).const_add _
  have he := (hr.pow 2).unique
    (hp.congr_of_eventuallyEq (Eventually.of_forall fun q => hatRoot_square i q t))
  apply hr.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (hatRoot_ne_zero i hs ht))).mpr
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_comm, mul_left_comm, mul_assoc] using he

lemma hatRoot_time_hasDerivAt (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hatRoot i s)
      ((hatCoordinate i t ^ 2 + 2 * hatCoordinate i t) * hatVelocity i /
        (2 * hatRoot i s t)) t := by
  have hc : DifferentiableAt ℝ (hatRadicand i s) t := by
    unfold hatRadicand nativeCubic
    have hh := (hatCoordinate_hasDerivAt i t).differentiableAt
    fun_prop
  have hr : DifferentiableAt ℝ (hatRoot i s) t := by
    unfold hatRoot
    exact (((Complex.differentiableAt_sqrt (hatRadicand_slit i hs ht)).restrictScalars ℝ).comp
      t hc).const_mul (hatMultiplier i)
  exact PainleveNativeExpandedLower.actualRoot_hasDerivAt_of_square
    (hatCoordinate_hasDerivAt i t) hr (hatRoot_ne_zero i hs ht)
      (fun q => hatRoot_square i s q)

lemma hat_endpoint_sum_zero {s : ℂ} (hs : s ∈ note9FullDomain) (F : ℂ → ℂ → ℂ) :
    ∑ i : Fin 8, (F (hatCoordinate i 1) (hatRoot i s 1) -
      F (hatCoordinate i 0) (hatRoot i s 0)) = 0 := by
  let V : Fin 8 → ℂ := fun j => F (hatCoordinate j 0) (hatRoot j s 0)
  have he (i : Fin 7) :
      F (hatCoordinate i.castSucc 1) (hatRoot i.castSucc s 1) = V i.succ := by
    dsimp [V]
    rw [hatRoot_joins hs i, (hatCoordinate_endpoints _).2,
      (hatCoordinate_endpoints _).1]
    rfl
  rw [Fin.sum_univ_castSucc]
  have he7 : F (hatCoordinate (Fin.last 7) 1) (hatRoot (Fin.last 7) s 1) = V 0 := by
    dsimp [V]
    rw [hatRoot_closed]
    norm_num [(hatCoordinate_endpoints _).1, (hatCoordinate_endpoints _).2, hatVertex]
  simp only [he, he7]
  change (∑ i : Fin 7, (V i.succ - V i.castSucc)) + (V 0 - V (Fin.last 7)) = 0
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ V
  have h2 := Fin.sum_univ_castSucc V
  linear_combination h2 - h1

/-- Regular actual points, with the native Weierstrass vertical scale unchanged. -/
def hatFiberPoint (i : Fin 8) (s : ℂ) (hs : s ∈ note9FullDomain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : lowerContourFiber s :=
  ⟨(hatCoordinate i t, ((Real.sqrt 3 : ℝ) : ℂ) * hatRoot i s t),
    lowerContour_regular_point _ _ _ (hatRoot_square i s t) (hatRoot_ne_zero i hs ht)⟩

/-- The L-shaped interior of the original polygon, not the old Note9 graph region. -/
def hatInterior : Set ℂ := {u | -6 < u.re ∧ u.re < 6 ∧ u.im < 6 ∧
  ((-1 < u.re ∧ -6 < u.im) ∨ 0 < u.im)}

lemma hat_root_enclosure {s : ℂ} (hs : s ∈ note9FullDomain) :
    nativeRoot1 s ∉ hatInterior ∧ nativeRoot2 s ∈ hatInterior ∧
      nativeRoot3 s ∈ hatInterior := by
  have hl := nativeRoots_locations hs.1
  have hn (j : Fin 3) : ‖cardanoRoot j s‖ < 4 :=
    nativeCubic_root_norm_lt_four hs.2 (cardanoRoot_equation j hs.1)
  have h1r := abs_le.mp (abs_re_le_norm (nativeRoot1 s))
  have h2r := abs_le.mp (abs_re_le_norm (nativeRoot2 s))
  have h2i := abs_le.mp (abs_im_le_norm (nativeRoot2 s))
  have h3r := abs_le.mp (abs_re_le_norm (nativeRoot3 s))
  have h3i := abs_le.mp (abs_im_le_norm (nativeRoot3 s))
  have hn2 : ‖nativeRoot2 s‖ < 4 := hn 1
  have hn3 : ‖nativeRoot3 s‖ < 4 := hn 0
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h.2.2.2 with h | h <;> linarith [hl.1, hl.2.1]
  · exact ⟨by linarith [h2r.1], by linarith [h2r.2],
      by linarith [h2i.2], Or.inr hl.2.2.1⟩
  · exact ⟨by linarith [h3r.1], by linarith [h3r.2], by linarith [h3i.2],
      Or.inl ⟨by linarith [hl.2.2.2.2], by linarith [h3i.1]⟩⟩

end WP.Analysis.PainleveActualHat
