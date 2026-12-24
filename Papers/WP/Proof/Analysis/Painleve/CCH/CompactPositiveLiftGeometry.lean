import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPositiveSevenPieceCycle
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact bounds and exact static coefficients on the original positive lift. -/
noncomputable section
namespace WP.Analysis.PainleveCompactReturn
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveNativeNote9Graph
open PainleveOriginalContour
open scoped Topology

def compactReturnDomain : Set ℂ := {s | 0 < s.im ∧ ‖s‖ < 5}

lemma compactReturnDomain_subset : compactReturnDomain ⊆ note9FullDomain := by
  intro s hs
  exact ⟨hs.1, by linarith [hs.2]⟩

lemma positiveCoordinate_norm (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖positivePieceCoordinate i t‖ ≤ 7 := by
  fin_cases i
  · exact prefixCoordinate_norm_upper 0 ht
  · exact prefixCoordinate_norm_upper 1 ht
  · exact prefixCoordinate_norm_upper 2 ht
  · change ‖positivePieceCoordinate (3 : Fin 7) t‖ ≤ 7
    rw [← criticalCoordinate_original]
    linarith [criticalCoordinate_norm_le ht]
  · exact suffixCoordinate_norm_upper 0 ht
  · exact suffixCoordinate_norm_upper 1 ht
  · exact suffixCoordinate_norm_upper 2 ht

lemma positiveRoot_norm {s : ℂ} (hs : ‖s‖ ≤ 5) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖positivePieceRoot i s t‖ ≤ 20 := by
  have hg := positiveCoordinate_norm i ht
  have hh : ‖nativeCubic (positivePieceCoordinate i t) s‖ ≤
      ‖positivePieceCoordinate i t‖ ^ 3 / 3 + ‖positivePieceCoordinate i t‖ ^ 2 + ‖s‖ := by
    unfold nativeCubic
    apply (norm_add_le _ _).trans
    gcongr
    calc
      _ ≤ ‖positivePieceCoordinate i t ^ 3 / 3‖ + ‖positivePieceCoordinate i t ^ 2‖ :=
        norm_add_le _ _
      _ = _ := by rw [norm_div, norm_pow, norm_pow]; norm_num
  have hb : ‖positivePieceCoordinate i t‖ ^ 3 / 3 + ‖positivePieceCoordinate i t‖ ^ 2 + ‖s‖ ≤
      (7 : ℝ) ^ 3 / 3 + 7 ^ 2 + 5 := by gcongr
  rw [← positivePieceRoot_square, norm_pow] at hh
  nlinarith [norm_nonneg (positivePieceRoot i s t)]

lemma positiveRoot_joint_continuous (i : Fin 7) :
    ContinuousOn (fun p : ℂ × ℝ => positivePieceRoot i p.1 p.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hm : Continuous (fun p : ℂ × ℝ => (p.1, 1 - p.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  exact ((fullPieceRoot_joint_continuous (positivePieceIndex i)).comp hm.continuousOn
    (fun p hp => ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩)).neg

lemma positiveRoot_time_differentiable (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (positivePieceRoot i s) t := by
  have hd : HasDerivAt (fun p : ℝ => 1 - p) (-1) t := (hasDerivAt_id t).const_sub 1
  exact (((fullPieceRoot_time_hasDerivAt (positivePieceIndex i) hs
    ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t hd).neg).differentiableAt

/-- The lower root gap is actually obtained from compactness, not a new field. -/
theorem exists_compact_root_gap (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ note9FullDomain) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ s ∈ K, ∀ (i : Fin 7) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        a ≤ ‖positivePieceRoot i s t‖ := by
  have hbound (i : Fin 7) : ∃ B : ℝ, ∀ p ∈ K ×ˢ Icc (0 : ℝ) 1,
      ‖(positivePieceRoot i p.1 p.2)⁻¹‖ ≤ B := by
    apply (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    apply ((positiveRoot_joint_continuous i).mono (Set.prod_mono hsub Subset.rfl)).inv₀
    intro p hp
    exact positivePieceRoot_ne_zero i (hsub hp.1) hp.2
  choose B hB using hbound
  let M := (∑ i : Fin 7, |B i|) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM1 : 1 ≤ M := by
    have hh : 0 ≤ ∑ i : Fin 7, |B i| := Finset.sum_nonneg (fun i _ => abs_nonneg (B i))
    dsimp [M]
    linarith
  refine ⟨1 / M, by positivity, (div_le_one hM).mpr hM1, ?_⟩
  intro s hs i t ht
  have hr : 0 < ‖positivePieceRoot i s t‖ :=
    norm_pos_iff.mpr (positivePieceRoot_ne_zero i (hsub hs) ht)
  have hi : ‖(positivePieceRoot i s t)⁻¹‖ ≤ M := by
    apply (hB i (s, t) ⟨hs, ht⟩).trans
    have hh : |B i| ≤ ∑ j : Fin 7, |B j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i)
    dsimp [M]
    linarith [le_abs_self (B i)]
  rw [norm_inv, ← one_div] at hi
  apply (div_le_iff₀ hM).mpr
  have hh := (div_le_iff₀ hr).mp hi
  nlinarith

/-- A true common compact parameter neighborhood stays in the original domain. -/
theorem exists_compact_parameter_tube (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ ε : ℝ, 0 < ε ∧
      IsCompact (cthickening ε K) ∧ cthickening ε K ⊆ note9FullDomain := by
  obtain ⟨ε₀, hε₀, hsub₀⟩ := hK.exists_cthickening_subset_open note9FullDomain_open
    (hsub.trans compactReturnDomain_subset)
  obtain ⟨ε₁, hε₁, hcomp₁⟩ := hK.exists_isCompact_cthickening
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_, ?_⟩
  · exact hcomp₁.of_isClosed_subset isClosed_cthickening
      (cthickening_mono (min_le_right _ _) K)
  · exact (cthickening_mono (min_le_left _ _) K).trans hsub₀

def positivePartialJ (i : Fin 7) (s : ℂ) (t : ℝ) : ℂ := positiveLongPartial false s i t

def positivePartialL (i : Fin 7) (s : ℂ) (t : ℝ) : ℂ := positiveLongPartial true s i t

def positiveTimeCorrection (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ t in (0 : ℝ)..1,
    positivePartialJ i s t * positivePieceVelocity i t / positivePieceRoot i s t ^ 3

def positiveBasePF (s : ℂ) : ℂ :=
  nativeRho s * nativePFPolynomial (-4) s / positivePieceRoot 0 s 0



def positivePFPrimitive (i : Fin 7) (s : ℂ) (t : ℝ) : ℂ :=
  nativeRho s * nativePFPolynomial (positivePieceCoordinate i t) s / positivePieceRoot i s t

def positivePolynomialPrimitive (u s : ℂ) : ℂ :=
  (2 / 15 : ℂ) * (-u ^ 5 / 5 - u ^ 4 + u ^ 3 + 9 * u ^ 2 + 6 * s * u + 3 * s * u ^ 2)

lemma positivePolynomialPrimitive_hasDerivAt (u s : ℂ) :
    HasDerivAt (fun v => positivePolynomialPrimitive v s) (nativePFPolynomial u s) u := by
  have h := hasDerivAt_id u
  have hh := ((((((h.pow 5).neg.div_const 5).sub (h.pow 4)).add (h.pow 3)).add
    ((h.pow 2).const_mul 9)).add (h.const_mul (6 * s))).add
      ((h.pow 2).const_mul (3 * s)) |>.const_mul (2 / 15 : ℂ)
  convert hh using 1
  · rfl
  · unfold nativePFPolynomial
    norm_num
    ring

lemma positivePFPrimitive_continuousOn (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (positivePFPrimitive i s) (Icc (0 : ℝ) 1) := by
  have hγ : Continuous (positivePieceCoordinate i) :=
    continuous_iff_continuousAt.mpr fun t => (positivePieceCoordinate_hasDerivAt i t).continuousAt
  have hP : Continuous (fun t => nativePFPolynomial (positivePieceCoordinate i t) s) := by
    unfold nativePFPolynomial
    fun_prop
  exact (continuousOn_const.mul hP.continuousOn).div (seven_reference_continuousOn i hs)
    (fun t ht => positivePieceRoot_ne_zero i hs ht)

lemma positivePFPrimitive_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (positivePFPrimitive i s)
      ((1 / positivePieceRoot i s t ^ 3 - nativeRho s * positivePieceRoot i s t) *
        positivePieceVelocity i t) t := by
  have hp : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : HasDerivAt (fun v : ℝ => 1 - v) (-1) t := (hasDerivAt_id t).const_sub 1
  have hh := ((fullPiecePFPrimitive_hasDerivAt (positivePieceIndex i) hs hp).scomp t hd).neg
  have he : positivePFPrimitive i s = fun v : ℝ =>
      -fullPiecePFPrimitive (positivePieceIndex i) s (1 - v) := by
    funext v
    dsimp [positivePFPrimitive, fullPiecePFPrimitive, positivePieceCoordinate, positivePieceRoot]
    rw [div_neg]
  simp only [neg_smul, one_smul, neg_neg] at hh
  rw [he]
  convert hh using 1
  · rfl
  · let r := fullPieceRoot (positivePieceIndex i) s (1 - t)
    let v := fullPieceVelocity (positivePieceIndex i) (1 - t)
    change (1 / (-r) ^ 3 - nativeRho s * (-r)) * (-v) =
      (1 / r ^ 3 - nativeRho s * r) * v
    rw [show (-r) ^ 3 = -(r ^ 3) by ring, div_neg]
    ring

lemma positivePartialJ_continuousOn (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (positivePartialJ i s) (Icc (0 : ℝ) 1) :=
  positiveLongPartial_continuous false i hs

lemma positivePartialJ_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (positivePartialJ i s)
      (positivePieceRoot i s t * positivePieceVelocity i t) t :=
  positiveLongPartial_hasDerivAt false i hs ht

lemma positivePartialJ_join (i : Fin 6) (s : ℂ) :
    positivePartialJ i.castSucc s 1 = positivePartialJ i.succ s 0 :=
  longPiecePartial_join _ i

lemma positivePartialJ_base (s : ℂ) : positivePartialJ 0 s 0 = 0 :=
  longPiecePartial_base _

lemma positivePartialJ_end (s : ℂ) : positivePartialJ 6 s 1 = positiveNote9Period s := by
  simp only [positivePartialJ, positiveLongPartial_end, positiveNote9Period_eq,
    Bool.false_eq_true, ite_false]

lemma positivePFPrimitive_join (i : Fin 6) {s : ℂ} (hs : s ∈ note9FullDomain) :
    positivePFPrimitive i.castSucc s 1 = positivePFPrimitive i.succ s 0 := by
  have hc : positivePieceCoordinate i.castSucc 1 = positivePieceCoordinate i.succ 0 := by
    fin_cases i <;> exact positivePieceCoordinate_join _
  have hr : positivePieceRoot i.castSucc s 1 = positivePieceRoot i.succ s 0 := by
    fin_cases i <;> exact positivePieceRoot_join _ hs
  rw [positivePFPrimitive, positivePFPrimitive, hc, hr]

lemma seven_endpoint_sum (F : Fin 7 → ℝ → ℂ)
    (hj : ∀ i : Fin 6, F i.castSucc 1 = F i.succ 0) :
    (∑ i : Fin 7, (F i 1 - F i 0)) = F 6 1 - F 0 0 := by
  have j0 : F 0 1 = F 1 0 := hj 0
  have j1 : F 1 1 = F 2 0 := hj 1
  have j2 : F 2 1 = F 3 0 := hj 2
  have j3 : F 3 1 = F 4 0 := hj 3
  have j4 : F 4 1 = F 5 0 := hj 4
  have j5 : F 5 1 = F 6 0 := hj 5
  norm_num only [Fin.sum_univ_succ]
  change (F 0 1 - F 0 0) + ((F 1 1 - F 1 0) + ((F 2 1 - F 2 0) +
    ((F 3 1 - F 3 0) + ((F 4 1 - F 4 0) + ((F 5 1 - F 5 0) +
      ((F 6 1 - F 6 0) + 0)))))) = _
  linear_combination j0 + j1 + j2 + j3 + j4 + j5

def timeCorrectionPrimitive (i : Fin 7) (s : ℂ) (t : ℝ) : ℂ :=
  positivePartialJ i s t * positivePFPrimitive i s t +
    nativeRho s * positivePartialJ i s t ^ 2 / 2 -
    nativeRho s * positivePolynomialPrimitive (positivePieceCoordinate i t) s

lemma timeCorrectionPrimitive_continuousOn (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (timeCorrectionPrimitive i s) (Icc (0 : ℝ) 1) := by
  have hγ : Continuous (positivePieceCoordinate i) :=
    continuous_iff_continuousAt.mpr fun t => (positivePieceCoordinate_hasDerivAt i t).continuousAt
  have hA : Continuous (fun t => positivePolynomialPrimitive (positivePieceCoordinate i t) s) := by
    unfold positivePolynomialPrimitive
    fun_prop
  exact (((positivePartialJ_continuousOn i hs).mul (positivePFPrimitive_continuousOn i hs)).add
    ((continuousOn_const.mul ((positivePartialJ_continuousOn i hs).pow 2)).div_const 2)).sub
      (continuousOn_const.mul hA.continuousOn)

lemma timeCorrectionPrimitive_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (timeCorrectionPrimitive i s)
      (positivePartialJ i s t * positivePieceVelocity i t / positivePieceRoot i s t ^ 3) t := by
  have hj := positivePartialJ_hasDerivAt i hs ht
  have hQ := positivePFPrimitive_hasDerivAt i hs ⟨ht.1.le, ht.2.le⟩
  have hA := (positivePolynomialPrimitive_hasDerivAt (positivePieceCoordinate i t) s).comp t
    (positivePieceCoordinate_hasDerivAt i t)
  have hh := ((hj.mul hQ).add (((hj.pow 2).const_mul (nativeRho s)).div_const 2)).sub
    (hA.const_mul (nativeRho s))
  convert hh using 1
  · rfl
  · unfold positivePFPrimitive
    have hr := positivePieceRoot_ne_zero i hs ⟨ht.1.le, ht.2.le⟩
    field_simp [hr]
    ring

lemma positiveTimeCorrection_identity {s : ℂ} (hs : s ∈ note9FullDomain) :
    positiveTimeCorrection s = positiveNote9Period s * positiveBasePF s +
      nativeRho s * positiveNote9Period s ^ 2 / 2 := by
  have hFTC (i : Fin 7) :
      (∫ t in (0 : ℝ)..1, positivePartialJ i s t * positivePieceVelocity i t /
        positivePieceRoot i s t ^ 3) =
      timeCorrectionPrimitive i s 1 - timeCorrectionPrimitive i s 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (timeCorrectionPrimitive_continuousOn i hs)
      (fun t ht => timeCorrectionPrimitive_hasDerivAt i hs ht)
    exact (((positivePartialJ_continuousOn i hs).mul (seven_velocity_continuous i).continuousOn).div
      ((seven_reference_continuousOn i hs).pow 3)
      (fun t ht => pow_ne_zero 3 (positivePieceRoot_ne_zero i hs ht))).intervalIntegrable_of_Icc
        (by norm_num)
  have hj (i : Fin 6) : timeCorrectionPrimitive i.castSucc s 1 =
      timeCorrectionPrimitive i.succ s 0 := by
    have hc : positivePieceCoordinate i.castSucc 1 = positivePieceCoordinate i.succ 0 := by
      fin_cases i <;> exact positivePieceCoordinate_join _
    simp only [timeCorrectionPrimitive, positivePartialJ_join, positivePFPrimitive_join i hs, hc]
  unfold positiveTimeCorrection
  simp only [hFTC]
  rw [seven_endpoint_sum _ hj]
  have hendC : positivePieceCoordinate (6 : Fin 7) 1 = -4 := suffix_final_coordinate
  have hendR : positivePieceRoot (6 : Fin 7) s 1 = positivePieceRoot 0 s 0 :=
    positivePieceRoot_join 6 hs
  simp only [timeCorrectionPrimitive, positivePartialJ_base, positivePartialJ_end,
    positivePFPrimitive, hendC, positive_base_coordinate, hendR, zero_mul, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, zero_sub, positiveBasePF]
  ring

lemma positivePeriod_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt positiveNote9Period (positiveNote9ReciprocalPeriod s / 2) s := by
  rw [funext positiveNote9Period_eq, positiveNote9ReciprocalPeriod_eq]
  exact nativeNote9CWPeriod_hasDerivAt_full hs

lemma positivePeriod_pf {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv (deriv positiveNote9Period) s + nativeRho s * positiveNote9Period s / 4 = 0 := by
  rw [funext positiveNote9Period_eq]
  have hh := nativeNote9CWPeriod_picard_fuchs_full hs
  convert hh using 1
  have hb := fullDomain_bad_parameters hs
  have h3 : 3 * s + 4 ≠ 0 := by
    intro he
    apply hb.2
    linear_combination he / 3
  unfold nativeRho
  field_simp [hb.1, h3]
  ring



lemma note9FullDomain_convex : Convex ℝ note9FullDomain := by
  have hh : Convex ℝ {s : ℂ | 0 < s.im} :=
    (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  have hb : Convex ℝ {s : ℂ | ‖s‖ < 21 / 4} := by
    simpa only [Metric.ball, dist_zero_right] using convex_ball (0 : ℂ) (21 / 4 : ℝ)
  exact hh.inter hb

def periodLine (a b : ℂ) (t : ℝ) : ℂ := a + (t : ℂ) * (b - a)
def positivePeriodJet (s : ℂ) : PrefixState :=
  ![positiveNote9Period s, positiveNote9ReciprocalPeriod s / 2]

lemma periodLine_hasDerivAt (a b : ℂ) (t : ℝ) :
    HasDerivAt (periodLine a b) (b - a) t := by
  have hh := ((hasDerivAt_id t).smul_const (b - a)).const_add a
  convert hh using 1
  · funext u
    simp only [periodLine, Complex.real_smul, id_eq]
  · simp

lemma periodLine_mem {a b : ℂ} (ha : a ∈ note9FullDomain) (hb : b ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : periodLine a b t ∈ note9FullDomain := by
  have hh := note9FullDomain_convex ha hb
    (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (show 1 - t + t = 1 by ring)
  convert hh using 1
  simp only [periodLine, Complex.real_smul]
  push_cast
  ring

lemma positiveReciprocal_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt positiveNote9ReciprocalPeriod (-(nativeRho s * positiveNote9Period s) / 2) s := by
  rw [funext positiveNote9ReciprocalPeriod_eq, positiveNote9Period_eq]
  exact nativeNote9CWReciprocal_hasDerivAt_full hs

lemma positivePeriod_zero_jet_unique {a : ℂ} (ha : a ∈ note9FullDomain)
    (hJ : positiveNote9Period a = 0) (hL : positiveNote9ReciprocalPeriod a = 0) :
    ∀ b ∈ note9FullDomain, positiveNote9Period b = 0 := by
  intro b hb
  let z := periodLine a b
  let v := b - a
  let Y := fun t : ℝ => positivePeriodJet (z t)
  let c := fun t : ℝ => nativeRho (z t) / 4
  let D := fun t : ℝ => (![v * Y t 1, -v * c t * Y t 0] : PrefixState)
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ note9FullDomain := periodLine_mem ha hb ht
  have hzd (t : ℝ) : HasDerivAt z v t := periodLine_hasDerivAt a b t
  have hYD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt Y (D t) t := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · change HasDerivAt (fun t => positiveNote9Period (z t)) (v * Y t 1) t
      exact (positivePeriod_hasDerivAt (hz t ht)).scomp t (hzd t)
    · change HasDerivAt (fun t => positiveNote9ReciprocalPeriod (z t) / 2)
        (-v * c t * Y t 0) t
      have hh := ((positiveReciprocal_hasDerivAt (hz t ht)).div_const 2).scomp t (hzd t)
      convert hh using 1
      · rfl
      · dsimp only [c, Y, positivePeriodJet]
        simp only [smul_eq_mul, Matrix.cons_val_zero]
        ring
  have hYc : ContinuousOn Y (Icc (0 : ℝ) 1) :=
    fun t ht => (hYD t ht).continuousAt.continuousWithinAt
  have hcc : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    have hz0 := fullDomain_bad_parameters (hz t ht)
    have h3 : 3 * z t + 4 ≠ 0 := by
      intro he
      apply hz0.2
      linear_combination he / 3
    have hzc := (hzd t).continuousAt
    have hden : ContinuousAt (fun u : ℝ => 3 * z u * (3 * z u + 4)) t :=
      (continuousAt_const.mul hzc).mul ((continuousAt_const.mul hzc).add continuousAt_const)
    have hcq : ContinuousAt (fun u : ℝ => (5 : ℂ) / (3 * z u * (3 * z u + 4)) / 4) t :=
      (continuousAt_const.div hden (mul_ne_zero (mul_ne_zero (by norm_num) hz0.1) h3)).div_const 4
    exact hcq.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcc
  have hBn : 0 ≤ B := (norm_nonneg (c 0)).trans (hB 0 (by norm_num))
  have hzero : Y 0 = 0 := by simp [Y, z, periodLine, positivePeriodJet, hJ, hL]
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖D t‖ ≤ (‖v‖ * (B + 1)) * ‖Y t‖ := by
    have hcB := hB t ⟨ht.1, ht.2.le⟩
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    fin_cases j
    · change ‖v * Y t 1‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ ‖v‖ * ‖Y t‖ := by gcongr; exact norm_le_pi_norm _ 1
        _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg v) hBn, norm_nonneg (Y t)]
    · change ‖-v * c t * Y t 0‖ ≤ _
      rw [norm_mul, norm_mul, norm_neg]
      calc
        _ ≤ ‖v‖ * B * ‖Y t‖ := by gcongr; exact norm_le_pi_norm _ 0
        _ ≤ _ := by nlinarith [norm_nonneg v, norm_nonneg (Y t)]
  have hall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hYc
    (fun t ht => (hYD t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hzero hbound
  have hh := congrArg (fun f : PrefixState => f 0) (hall 1 (by norm_num))
  simpa only [Y, z, periodLine, Complex.ofReal_one, one_mul, add_sub_cancel,
    positivePeriodJet, Matrix.cons_val_zero, Pi.zero_apply] using hh

lemma positivePeriodJet_ne_zero {s : ℂ} (hs : s ∈ note9FullDomain) : positivePeriodJet s ≠ 0 := by
  intro he
  have hJ : positiveNote9Period s = 0 := congrArg (fun f : PrefixState => f 0) he
  have hL : positiveNote9ReciprocalPeriod s = 0 := by
    have hh := congrArg (fun f : PrefixState => f 1) he
    change positiveNote9ReciprocalPeriod s / 2 = 0 at hh
    exact (div_eq_zero_iff).mp hh |>.resolve_right (by norm_num)
  have hall := positivePeriod_zero_jet_unique hs hJ hL
  have hn := PainleveNativeLowerContour.nativeLowerContourPeriod_imaginary_zero_limit_value.norm
    |>.eventually_const_lt (by norm_num : (0 : ℝ) < ‖(-24 / 5 : ℂ)‖)
  have htmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 6) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, hnt⟩ := (htmem.and hn).exists
  have hb : (t : ℂ) * I ∈ PainleveNativeLowerContour.lowerContourDomain := by
    constructor
    · simpa using ht.1
    · simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1] using ht.2
  have hfull : (t : ℂ) * I ∈ note9FullDomain := ⟨hb.1, by linarith [hb.2]⟩
  have hj := hall _ hfull
  rw [positiveNote9Period_eq, nativeNote9CWPeriod_eq hb] at hj
  rw [hj, norm_zero] at hnt
  exact (lt_irrefl (0 : ℝ)) hnt

lemma positivePeriodJet_continuousOn : ContinuousOn positivePeriodJet note9FullDomain := by
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · exact nativeNote9CWPeriod_analytic_full.continuousOn.congr
      (fun s _ => show positivePeriodJet s (0 : Fin 2) = nativeNote9CWPeriod s from
        positiveNote9Period_eq s)
  · exact (nativeNote9CWReciprocal_analytic_full.continuousOn.div_const 2).congr
      (fun s _ => by
        change positiveNote9ReciprocalPeriod s / 2 = nativeNote9CWReciprocalPeriod s / 2
        rw [positiveNote9ReciprocalPeriod_eq])

/-- Only the joint actual PF jet is separated from zero; J itself may vanish. -/
theorem exists_compact_period_jet_gap (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ note9FullDomain) : ∃ d : ℝ, 0 < d ∧ ∀ s ∈ K, d ≤ ‖positivePeriodJet s‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hne
      ((positivePeriodJet_continuousOn.mono hsub).norm)
    exact ⟨‖positivePeriodJet s‖, norm_pos_iff.mpr (positivePeriodJet_ne_zero (hsub hs)),
      fun q hq => hmin hq⟩
  · exact ⟨1, by norm_num, fun s hs => False.elim (hne ⟨s, hs⟩)⟩

end WP.Analysis.PainleveCompactReturn
