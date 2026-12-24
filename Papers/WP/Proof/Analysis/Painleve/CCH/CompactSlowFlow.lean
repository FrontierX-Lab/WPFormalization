import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntranceToFixedBulk
import Mathlib.Analysis.ODE.DiscreteGronwall

/-! A genuine uniform local slow flow, with the unchanged original positive periods. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveBulkAdiabatic
open Complex Set Filter Metric MeasureTheory
open PainleveFiniteBulk PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix
open PainlevePositiveSuffix PainleveCriticalSegment PainleveNativeElliptic
open PainleveNote9FullDomain PainleveNativeActual PainleveNativeEnergy PainleveOriginalContour
open scoped Topology NNReal

def bulkOuter (ζ : ℝ) : Set ℂ :=
  {s | ζ / 2 ≤ s.im ∧ s.im ≤ 3 * ζ ∧ |s.re| ≤ 3 * ζ}

lemma bulkOuter_compact (ζ : ℝ) : IsCompact (bulkOuter ζ) := by
  have hc : IsClosed (bulkOuter ζ) :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re.abs continuous_const))
  apply (isCompact_closedBall (0 : ℂ) (6 * ζ)).of_isClosed_subset hc
  intro s hs
  apply mem_closedBall.mpr
  rw [dist_zero_right]
  have hi : |s.im| ≤ 3 * ζ := by
    have hz : 0 ≤ ζ := by linarith [hs.1, hs.2.1]
    rw [abs_of_nonneg (by linarith [hs.1])]
    exact hs.2.1
  exact (Complex.norm_le_abs_re_add_abs_im s).trans (by linarith [hs.2.2])

lemma bulkOuter_convex (ζ : ℝ) : Convex ℝ (bulkOuter ζ) := by
  have h₁ : Convex ℝ {s : ℂ | ζ / 2 ≤ s.im} :=
    (convex_Ici _).linear_preimage Complex.imLm
  have h₂ : Convex ℝ {s : ℂ | s.im ≤ 3 * ζ} :=
    (convex_Iic _).linear_preimage Complex.imLm
  have h₃ : Convex ℝ {s : ℂ | |s.re| ≤ 3 * ζ} := by
    convert (convex_Icc (-(3 * ζ)) (3 * ζ)).linear_preimage Complex.reLm using 1
    ext s
    simp only [mem_ofPred_eq, Set.mem_preimage, mem_Icc, abs_le]
    rfl
  exact h₁.inter (h₂.inter h₃)

lemma bulkOuter_domain {ζ : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) :
    bulkOuter ζ ⊆ compactReturnDomain := by
  intro s hs
  have hi : 0 ≤ s.im := by linarith [hs.1]
  have hn := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg hi] at hn
  exact ⟨by linarith [hs.1], by linarith [hs.2.1, hs.2.2]⟩

lemma fixedBulk_mem_outer {ζ : ℝ} (hζ : 0 ≤ ζ) {s : ℂ}
    (hs : s ∈ fixedBulkCompact ζ) : s ∈ bulkOuter ζ := by
  exact ⟨by linarith [hs.1], by linarith [hs.2.1], by linarith [hs.2.1, hs.2.2]⟩

lemma fixedBulk_ball_outer {ζ r : ℝ} (hζ : 0 < ζ) (hr : r ≤ ζ / 4)
    {s t : ℂ} (hs : s ∈ fixedBulkCompact ζ) (ht : ‖t - s‖ ≤ r) :
    t ∈ bulkOuter ζ := by
  have hi := (abs_le.mp ((Complex.abs_im_le_norm (t - s)).trans ht))
  have hre := (abs_le.mp ((Complex.abs_re_le_norm (t - s)).trans ht))
  simp only [Complex.sub_im, Complex.sub_re] at hi hre
  have hsre := abs_le.mp hs.2.2
  exact ⟨by linarith [hs.1], by linarith [hs.2.1], abs_le.mpr
    ⟨by linarith [hsre.1, hs.2.1], by linarith [hsre.2, hs.2.1]⟩⟩

def slowState (s z : ℂ) : PrefixState := ![s, z]
def slowField (y : PrefixState) : PrefixState :=
  ![-2 * positiveNote9Period (y 0) / y 1, positiveNote9ReciprocalPeriod (y 0)]

lemma slowState_norm (s z : ℂ) : ‖slowState s z‖ = max ‖s‖ ‖z‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg s) (le_max_left _ _))).mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm (slowState s z) 0) (norm_le_pi_norm (slowState s z) 1)

lemma slowField_period_bounds {K : Set ℂ} (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) (hconv : Convex ℝ K) :
    ∃ H : ℝ, 1 ≤ H ∧
      (∀ s ∈ K, ‖positiveNote9Period s‖ ≤ H ∧ ‖positiveNote9ReciprocalPeriod s‖ ≤ H) ∧
      (∀ s ∈ K, ∀ t ∈ K,
        ‖positiveNote9Period t - positiveNote9Period s‖ ≤ H * ‖t - s‖ ∧
        ‖positiveNote9ReciprocalPeriod t - positiveNote9ReciprocalPeriod s‖ ≤
          H ^ 2 * ‖t - s‖) := by
  obtain ⟨ε, H, Ct, Cg, _, hH, _, _, hb, _⟩ := exists_compact_analytic_bounds K hK hsub
  let H' := max H 1
  have hH' : 1 ≤ H' := le_max_right _ _
  have hnorm (s : ℂ) (hs : s ∈ K) :
      ‖positiveNote9Period s‖ ≤ H' ∧ ‖positiveNote9ReciprocalPeriod s‖ ≤ H' ∧
      ‖nativeRho s‖ ≤ H' :=
    ⟨(hb s hs 0).trans (le_max_left _ _),
      (hb s hs 1).trans (le_max_left _ _), (hb s hs 2).trans (le_max_left _ _)⟩
  refine ⟨H', hH', fun s hs => ⟨(hnorm s hs).1, (hnorm s hs).2.1⟩, ?_⟩
  intro s hs t ht
  constructor
  · apply Convex.norm_image_sub_le_of_norm_deriv_le
      (fun q hq =>
        (positivePeriod_hasDerivAt (compactReturnDomain_subset (hsub hq))).differentiableAt)
      (fun q hq => ?_) hconv hs ht
    rw [(positivePeriod_hasDerivAt (compactReturnDomain_subset (hsub hq))).deriv, norm_div]
    norm_num
    linarith [(hnorm q hq).2.1, norm_nonneg (positiveNote9ReciprocalPeriod q)]
  · apply Convex.norm_image_sub_le_of_norm_deriv_le
      (fun q hq =>
        (positiveReciprocal_hasDerivAt (compactReturnDomain_subset (hsub hq))).differentiableAt)
      (fun q hq => ?_) hconv hs ht
    rw [(positiveReciprocal_hasDerivAt (compactReturnDomain_subset (hsub hq))).deriv,
      norm_div, norm_neg, norm_mul]
    norm_num
    have hprod : ‖nativeRho q‖ * ‖positiveNote9Period q‖ ≤ H' ^ 2 := by
      calc _ ≤ H' * H' := mul_le_mul (hnorm q hq).2.2 (hnorm q hq).1
            (norm_nonneg _) (by linarith)
           _ = _ := (pow_two _).symm
    nlinarith [sq_nonneg H']

lemma slowField_norm {H : ℝ} (hH : 0 ≤ H) {y : PrefixState}
    (hJ : ‖positiveNote9Period (y 0)‖ ≤ H)
    (hL : ‖positiveNote9ReciprocalPeriod (y 0)‖ ≤ H)
    (hz : 1 / 2 ≤ ‖y 1‖) : ‖slowField y‖ ≤ 5 * H := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖-2 * positiveNote9Period (y 0) / y 1‖ ≤ _
    rw [norm_div, norm_mul]
    norm_num
    apply (div_le_iff₀ (by linarith : 0 < ‖y 1‖)).mpr
    nlinarith
  · exact hL.trans (by nlinarith)

lemma slowField_lip {H : ℝ} (hH : 1 ≤ H) {y z : PrefixState}
    (hJ : ‖positiveNote9Period (z 0)‖ ≤ H)
    (hDJ : ‖positiveNote9Period (y 0) - positiveNote9Period (z 0)‖ ≤ H * ‖y 0 - z 0‖)
    (hDL : ‖positiveNote9ReciprocalPeriod (y 0) - positiveNote9ReciprocalPeriod (z 0)‖ ≤
      H ^ 2 * ‖y 0 - z 0‖) (hy : 1 / 2 ≤ ‖y 1‖) (hz : 1 / 2 ≤ ‖z 1‖) :
    ‖slowField y - slowField z‖ ≤ (12 * H + H ^ 2) * ‖y - z‖ := by
  have hyn : y 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzn : z 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have h₀ : ‖y 0 - z 0‖ ≤ ‖y - z‖ := norm_le_pi_norm (y - z) 0
  have h₁ : ‖y 1 - z 1‖ ≤ ‖y - z‖ := norm_le_pi_norm (y - z) 1
  have hfrac : positiveNote9Period (y 0) / y 1 - positiveNote9Period (z 0) / z 1 =
      (positiveNote9Period (y 0) - positiveNote9Period (z 0)) / y 1 +
        positiveNote9Period (z 0) * (z 1 - y 1) / (y 1 * z 1) := by
    field_simp
    ring
  have hfirst : ‖(positiveNote9Period (y 0) - positiveNote9Period (z 0)) / y 1‖ ≤
      2 * H * ‖y - z‖ := by
    rw [norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖y 1‖)).mpr
    have hd := hDJ.trans (mul_le_mul_of_nonneg_left h₀ (by linarith))
    have hp := mul_nonneg (mul_nonneg (show 0 ≤ H by linarith) (norm_nonneg (y - z)))
      (sub_nonneg.mpr hy)
    nlinarith
  have hsecond : ‖positiveNote9Period (z 0) * (z 1 - y 1) / (y 1 * z 1)‖ ≤
      4 * H * ‖y - z‖ := by
    rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
    apply (div_le_iff₀ (by positivity : 0 < ‖y 1‖ * ‖z 1‖)).mpr
    have hp : (1 / 4 : ℝ) ≤ ‖y 1‖ * ‖z 1‖ := by nlinarith
    have hd := mul_le_mul hJ h₁ (norm_nonneg _) (by linarith : 0 ≤ H)
    have ht : 0 ≤ H * ‖y - z‖ := mul_nonneg (by linarith) (norm_nonneg _)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hp)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖-2 * positiveNote9Period (y 0) / y 1 -
      -2 * positiveNote9Period (z 0) / z 1‖ ≤ _
    rw [show -2 * positiveNote9Period (y 0) / y 1 -
        -2 * positiveNote9Period (z 0) / z 1 = -2 *
        (positiveNote9Period (y 0) / y 1 - positiveNote9Period (z 0) / z 1) by ring,
      norm_mul, hfrac]
    have hn := norm_add_le
      ((positiveNote9Period (y 0) - positiveNote9Period (z 0)) / y 1)
      (positiveNote9Period (z 0) * (z 1 - y 1) / (y 1 * z 1))
    norm_num
    nlinarith [sq_nonneg H, norm_nonneg (y - z)]
  · exact hDL.trans (by nlinarith [sq_nonneg H, norm_nonneg (y - z)])

def flowRadius (ζ : ℝ) : ℝ := min (ζ / 4) (1 / 8)
def flowBound (H : ℝ) : ℝ := 5 * H
def flowLip (H : ℝ) : ℝ := 12 * H + H ^ 2

lemma flowRadius_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < flowRadius ζ :=
  lt_min (by positivity) (by norm_num)

lemma shifted_state_tube {ζ : ℝ} (hζ : 0 < ζ) {s z : ℂ}
    (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {v : PrefixState} (hv : ‖v‖ ≤ flowRadius ζ) :
    (slowState s z + v) 0 ∈ bulkOuter ζ ∧
      1 / 2 ≤ ‖(slowState s z + v) 1‖ ∧ ‖(slowState s z + v) 1‖ ≤ 2 := by
  have h₀ : ‖v 0‖ ≤ flowRadius ζ := (norm_le_pi_norm v 0).trans hv
  have h₁ : ‖v 1‖ ≤ flowRadius ζ := (norm_le_pi_norm v 1).trans hv
  have hr₀ : flowRadius ζ ≤ ζ / 4 := min_le_left _ _
  have hr₁ : flowRadius ζ ≤ 1 / 8 := min_le_right _ _
  have he : (slowState s z + v) 0 ∈ bulkOuter ζ := by
    apply fixedBulk_ball_outer hζ hr₀ hs
    simpa [slowState] using h₀
  refine ⟨he, ?_, ?_⟩
  · have hh := norm_add_le (z + v 1) (-v 1)
    rw [show (z + v 1) + -v 1 = z by abel, norm_neg] at hh
    change 1 / 2 ≤ ‖z + v 1‖
    rw [hz] at hh
    linarith
  · change ‖z + v 1‖ ≤ 2
    exact (norm_add_le _ _).trans (by rw [hz]; linarith)

lemma exists_slow_bounds {ζ : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) :
    ∃ H : ℝ, 1 ≤ H ∧
      (∀ s ∈ bulkOuter ζ, ‖positiveNote9Period s‖ ≤ H ∧
        ‖positiveNote9ReciprocalPeriod s‖ ≤ H) ∧
      ∀ s ∈ fixedBulkCompact ζ, ∀ z : ℂ, ‖z‖ = 1 →
        (∀ v : PrefixState, ‖v‖ ≤ flowRadius ζ →
          ‖slowField (slowState s z + v)‖ ≤ flowBound H) ∧
        (∀ v w : PrefixState, ‖v‖ ≤ flowRadius ζ → ‖w‖ ≤ flowRadius ζ →
          ‖slowField (slowState s z + v) - slowField (slowState s z + w)‖ ≤
            flowLip H * ‖v - w‖) := by
  obtain ⟨H, hH, hb, hl⟩ := slowField_period_bounds (bulkOuter_compact ζ)
    (bulkOuter_domain hζ hζsmall) (bulkOuter_convex ζ)
  refine ⟨H, hH, hb, ?_⟩
  intro s hs z hz
  constructor
  · intro v hv
    have ht := shifted_state_tube hζ hs hz hv
    exact slowField_norm (by linarith) (hb _ ht.1).1 (hb _ ht.1).2 ht.2.1
  · intro v w hv hw
    have ht := shifted_state_tube hζ hs hz hv
    have hu := shifted_state_tube hζ hs hz hw
    have hd := slowField_lip hH (hb _ hu.1).1
      (hl _ hu.1 _ ht.1).1 (hl _ hu.1 _ ht.1).2 ht.2.1 hu.2.1
    simpa only [add_sub_add_left_eq_sub, flowLip] using hd

def slowPath (y : PrefixState) (f : PrefixSpace) (t : ℝ) : PrefixState :=
  y + f (prefixProjection t)

def IsUnitSlowFlow (a r B : ℝ) (y : PrefixState) (f : PrefixSpace) : Prop :=
  f ⟨0, by norm_num⟩ = 0 ∧ ‖f‖ ≤ a * B ∧ a * B ≤ r ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (slowPath y f)
      (a • slowField (slowPath y f t)) (Icc (0 : ℝ) 1) t)

theorem exists_unit_slow_flow {r B D a : ℝ} (_hr : 0 < r) (hB : 0 ≤ B)
    (ha : 0 < a) (hsize : a * B ≤ r) (hcontract : a * D ≤ 1 / 2)
    (y : PrefixState)
    (hb : ∀ v : PrefixState, ‖v‖ ≤ r → ‖slowField (y + v)‖ ≤ B)
    (hl : ∀ v w : PrefixState, ‖v‖ ≤ r → ‖w‖ ≤ r →
      ‖slowField (y + v) - slowField (y + w)‖ ≤ D * ‖v - w‖) :
    ∃ f : PrefixSpace, IsUnitSlowFlow a r B y f := by
  let F : PrefixTime × PrefixStateBall r → PrefixState :=
    fun p => a • slowField (y + p.2.val)
  have hLip : ∀ t v w, ‖F (t, v) - F (t, w)‖ ≤
      (1 / 2 : ℝ) * ‖(v : PrefixState) - (w : PrefixState)‖ := by
    intro t v w
    dsimp only [F]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hv : ‖(v : PrefixState)‖ ≤ r := by simpa using mem_closedBall.mp v.property
    have hw : ‖(w : PrefixState)‖ ≤ r := by simpa using mem_closedBall.mp w.property
    exact ((mul_le_mul_of_nonneg_left (hl v w hv hw) ha.le).trans (by
      nlinarith [norm_nonneg ((v : PrefixState) - w)]))
  have hF : Continuous F := by
    have hfun : LipschitzWith (1 / 2 : ℝ≥0)
        (fun v : PrefixStateBall r => a • slowField (y + v.val)) := by
      apply LipschitzWith.of_dist_le_mul
      intro v w
      simpa only [dist_eq_norm, Subtype.dist_eq, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat] using hLip ⟨0, by norm_num⟩ v w
    exact hfun.continuous.comp continuous_snd
  have hn : ∀ p, ‖F p‖ ≤ a * B := by
    intro p
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    gcongr
    exact hb p.2 (by simpa using mem_closedBall.mp p.2.property)
  obtain ⟨f, hf, hfn, hf₀, _hfeq, hfd⟩ := exists_prefix_piece_flow F hF
    (mul_nonneg ha.le hB) hn hLip 0 (by simpa using hsize)
  refine ⟨f, hf₀, by simpa using hfn, hsize, ?_⟩
  intro t ht
  have hd := (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) y).add (hfd ⟨t, ht⟩)
  convert hd using 1
  · rfl
  · simp only [zero_add, F, prefixStateLift, slowPath, prefixProjection,
      projIcc_of_mem zero_le_one ht]

lemma unit_slow_tube {a r B : ℝ} {y : PrefixState} {f : PrefixSpace}
    (hf : IsUnitSlowFlow a r B y f) (t : ℝ) : ‖slowPath y f t - y‖ ≤ r := by
  simpa only [slowPath, add_sub_cancel_left] using
    ((BoundedContinuousFunction.norm_coe_le_norm f (prefixProjection t)).trans
      hf.2.1).trans hf.2.2.1

lemma unit_slow_initial {a r B : ℝ} {y : PrefixState} {f : PrefixSpace}
    (hf : IsUnitSlowFlow a r B y f) : slowPath y f 0 = y := by
  simp only [slowPath, prefixProjection, projIcc_of_mem zero_le_one (by norm_num :
    (0 : ℝ) ∈ Icc (0 : ℝ) 1), hf.1, add_zero]

lemma unit_slow_conserved {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    {s z : ℂ} (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (flowRadius ζ) B (slowState s z) f) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      slowPath (slowState s z) f t 1 * positiveNote9Period (slowPath (slowState s z) f t 0) =
        z * positiveNote9Period s := by
  let u := slowPath (slowState s z) f
  have htube (t : ℝ) : u t 0 ∈ bulkOuter ζ ∧ 1 / 2 ≤ ‖u t 1‖ := by
    have hu : ‖f (prefixProjection t)‖ ≤ flowRadius ζ := by
      simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hf t
    exact (shifted_state_tube hζ hs hz hu).imp_right (fun h => h.1)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => u t 1 * positiveNote9Period (u t 0)) 0
        (Icc (0 : ℝ) 1) t := by
    have hdu := hf.2.2.2 t ht
    have hd₀ := hasDerivWithinAt_pi.mp hdu 0
    have hd₁ := hasDerivWithinAt_pi.mp hdu 1
    have hJP := positivePeriod_hasDerivAt
      (compactReturnDomain_subset (bulkOuter_domain hζ hζsmall (htube t).1))
    have hJ := hJP.scomp_hasDerivWithinAt t hd₀
    have hh := hd₁.mul hJ
    convert hh using 1
    · rfl
    change (0 : ℂ) = (a : ℂ) * positiveNote9ReciprocalPeriod (u t 0) *
      positiveNote9Period (u t 0) + u t 1 *
      ((a : ℂ) * (-2 * positiveNote9Period (u t 0) / u t 1) *
        (positiveNote9ReciprocalPeriod (u t 0) / 2))
    have hn : u t 1 ≠ 0 := norm_pos_iff.mp (by linarith [(htube t).2])
    field_simp
    ring
  intro t ht
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' (C := (0 : ℝ)) hd
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  have hzero : u 0 = slowState s z := unit_slow_initial hf
  rw [hzero] at hn
  exact hn

end WP.Analysis.PainleveBulkAdiabatic

