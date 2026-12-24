import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPositiveSuffixContinuation
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualInitialPeriodConstantMatching
import Papers.WP.Proof.Analysis.SqrtPerturbation

/-! One complete positive lifted loop on one matching entrance tuple. The
entrance index is not a return counter; a nontrivial time-return and its
leading flux are separate conclusions, not supplied by this construction. -/
noncomputable section
namespace WP.Analysis.PainlevePositiveSuffix
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainleveCriticalSegment PainleveBorel PainleveNativeEnergy
open PainleveNativeElliptic PainleveNote9FullDomain PainleveNativeActual PainleveInitialMatching
open PainleveEntranceEnergy PainleveEntranceSequence PainleveLogEntrance
open PainleveNativeLowerContour PainleveNativeNote9Graph
open scoped Topology

def criticalEndState (x s : ℂ) (f : PrefixSpace) : PrefixState :=
  ![criticalCurveX x criticalTimeConstant criticalEnergyConstant (criticalLogRadius ‖x‖) f 1 - x,
    x * (criticalCurveS x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
      (criticalLogRadius ‖x‖) f 1 - criticalSigma x s)]

lemma exists_critical_suffix_seed_threshold : ∃ T : ℝ, 0 < T ∧ ∀ ρ : ℝ, T ≤ ρ →
    2000000 ≤ ρ ∧ 1 ≤ criticalLogRadius ρ ∧
    criticalEnergyConstant * criticalLogRadius ρ / (2 * ρ) ≤ 1 := by
  have he : Tendsto (fun ρ : ℝ =>
      criticalEnergyConstant * criticalLogRadius ρ / (2 * ρ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun ρ : ℝ => Real.log ρ / ρ) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hh := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add hlog).const_mul
      (criticalEnergyConstant / 2)
    simpa only [zero_add, mul_zero] using hh.congr (fun ρ => by
      dsimp [criticalLogRadius]
      ring)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (he.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨max T₀ 2000000, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2000000)
    (le_max_right _ _), ?_⟩
  intro ρ hρ
  have hm : 2000000 ≤ ρ := (le_max_right _ _).trans hρ
  refine ⟨hm, ?_, (hT₀ ρ ((le_max_left _ _).trans hρ)).le⟩
  dsimp [criticalLogRadius]
  linarith [Real.log_nonneg (show 1 ≤ ρ by linarith)]

lemma criticalEndState_bound {x s : ℂ} {p : Fin 3 → PrefixSpace} {f : PrefixSpace}
    (hq : IsActualCriticalPiece x s p f) (hx : 0 < ‖x‖)
    (hL : 1 ≤ criticalLogRadius ‖x‖)
    (hE : criticalEnergyConstant * criticalLogRadius ‖x‖ / (2 * ‖x‖) ≤ 1) :
    ‖criticalEndState x s f‖ ≤ criticalTimeConstant * criticalLogRadius ‖x‖ / 2 + 13 := by
  let KA := criticalTimeConstant
  let KE := criticalEnergyConstant
  let L := criticalLogRadius ‖x‖
  let σ := criticalSigma x s
  have hc := hq.2.2.2 1 (by norm_num)
  have hA := hc.2.2.2.2.2.2.1
  have hEn := hc.2.2.2.2.2.2.2
  have hg : ‖criticalEnergyProfile x 1‖ ≤ 12 / ‖x‖ := by
    have hh := criticalEnergyProfile_bound x (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    have hn : ‖criticalCoordinate 1‖ ^ 2 = 2 := by
      rw [criticalCoordinate_norm_sq]
      norm_num [criticalA]
    rw [hn] at hh
    simpa only [show (6 * 2 : ℝ) = 12 by norm_num] using hh
  have hB : ‖x * (criticalCurveS x σ KA KE L f 1 - σ)‖ ≤ 13 := by
    rw [norm_mul]
    have hh : ‖criticalCurveS x σ KA KE L f 1 - σ‖ ≤
        12 / ‖x‖ + KE * L / (2 * ‖x‖ ^ 2) := by
      have he : criticalCurveS x σ KA KE L f 1 - σ =
          (criticalCurveS x σ KA KE L f 1 - (σ + criticalEnergyProfile x 1)) +
            criticalEnergyProfile x 1 := by ring
      rw [he]
      calc
        _ ≤ ‖criticalCurveS x σ KA KE L f 1 - (σ + criticalEnergyProfile x 1)‖ +
            ‖criticalEnergyProfile x 1‖ := norm_add_le _ _
        _ ≤ KE * L / (2 * ‖x‖ ^ 2) + 12 / ‖x‖ := add_le_add hEn hg
        _ = _ := by ring
    have hh' := mul_le_mul_of_nonneg_left hh hx.le
    have he : ‖x‖ * (12 / ‖x‖ + KE * L / (2 * ‖x‖ ^ 2)) =
        12 + KE * L / (2 * ‖x‖) := by field_simp
    rw [he] at hh'
    linarith
  have hn : 0 ≤ KA * L := by dsimp [KA]; norm_num [criticalTimeConstant]; positivity
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  fin_cases j
  · change ‖criticalCurveX x KA KE L f 1 - x‖ ≤ KA * L / 2 + 13
    linarith
  · change ‖x * (criticalCurveS x σ KA KE L f 1 - σ)‖ ≤ KA * L / 2 + 13
    linarith

lemma critical_suffix_state_join {x s : ℂ} (hx : x ≠ 0) (f : PrefixSpace) :
    x + criticalEndState x s f 0 =
      criticalCurveX x criticalTimeConstant criticalEnergyConstant (criticalLogRadius ‖x‖) f 1 ∧
    criticalSigma x s + criticalEndState x s f 1 / x =
      criticalCurveS x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
        (criticalLogRadius ‖x‖) f 1 := by
  constructor
  · simp [criticalEndState]
  · simp [criticalEndState, hx]

lemma critical_suffix_sheet_join {x s : ℂ} (hx : x ≠ 0)
    (hσ : criticalSigma x s ∈ note9FullDomain) (f : PrefixSpace) :
    prefixAnchoredRoot (suffixReferenceRoot 0 (criticalSigma x s) 0) x
        (criticalEndState x s f 1) =
      criticalCurveV x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
        (criticalLogRadius ‖x‖) f 1 := by
  rw [← critical_suffix_reference_join hσ]
  dsimp [criticalEndState, criticalCurveV, criticalCurveS, criticalAnchoredRoot,
    prefixAnchoredRoot]
  congr 1
  congr 1
  field_simp
  ring

lemma actual_suffix_piece_end_jet {i : Fin 3} {s x : ℂ} {b : PrefixState} {f : PrefixSpace}
    (hq : IsActualSuffixPiece i s x b f) :
    AnalyticAt ℂ (actualNativeSolution .upper) (x + f ⟨1, by norm_num⟩ 0) ∧
    actualNativeSolution .upper (x + f ⟨1, by norm_num⟩ 0) = suffixCoordinate i 1 ∧
    deriv (actualNativeSolution .upper) (x + f ⟨1, by norm_num⟩ 0) =
      prefixAnchoredRoot (suffixReferenceRoot i s 1) x (f ⟨1, by norm_num⟩ 1) := by
  have hh := hq.2.2 1 (by norm_num)
  simpa only [suffixCurveX, suffixCurveV,
    prefixCurveState_at f (t := (1 : ℝ)) (by norm_num)] using
    (show AnalyticAt ℂ (actualNativeSolution .upper) (suffixCurveX x f 1) ∧
      actualNativeSolution .upper (suffixCurveX x f 1) = suffixCoordinate i 1 ∧
      deriv (actualNativeSolution .upper) (suffixCurveX x f 1) = suffixCurveV i s x f 1 from
        ⟨hh.1, hh.2.1, hh.2.2.1⟩)

/-- The three final pieces genuinely start at the same critical endpoint. -/
theorem exists_actual_suffix_from_critical : ∃ T : ℝ, 0 < T ∧ ∀ (s x : ℂ),
    criticalSigma x s ∈ note9FullDomain → ‖criticalSigma x s‖ ≤ 1 / 200 → T ≤ ‖x‖ →
    x.im ≤ -‖x‖ / 2 → ∀ (p : Fin 3 → PrefixSpace) (c : PrefixSpace),
    IsActualCriticalPiece x s p c → ∃ q : Fin 3 → PrefixSpace,
      q 0 ⟨0, by norm_num⟩ = criticalEndState x s c ∧
      q 1 ⟨0, by norm_num⟩ = q 0 ⟨1, by norm_num⟩ ∧
      q 2 ⟨0, by norm_num⟩ = q 1 ⟨1, by norm_num⟩ ∧
      (∀ i, IsActualSuffixPiece i (criticalSigma x s) x (q i ⟨0, by norm_num⟩) (q i)) ∧
      actualNativeSolution .upper (suffixCurveX x (q 2) 1) = -4 := by
  obtain ⟨T₀, hT₀, hpiece⟩ := exists_actual_log_suffix_piece
  obtain ⟨T₁, _, hseed⟩ := exists_critical_suffix_seed_threshold
  refine ⟨max T₀ T₁, hT₀.trans_le (le_max_left _ _), ?_⟩
  intro s x hσH hσs hx him p c hc
  have hxt : T₀ ≤ ‖x‖ := (le_max_left _ _).trans hx
  obtain ⟨hρ, hL, hE⟩ := hseed ‖x‖ ((le_max_right _ _).trans hx)
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  let σ := criticalSigma x s
  let D := criticalTimeConstant * criticalLogRadius ‖x‖ / 2 + 13
  have hD : D + 30000 ≤ suffixRadius ‖x‖ := by
    have hka : 0 ≤ criticalTimeConstant * criticalLogRadius ‖x‖ := by
      norm_num [criticalTimeConstant]; positivity
    dsimp [D, suffixRadius]
    linarith
  have hb : ‖criticalEndState x s c‖ ≤ D := criticalEndState_bound hc hxp hL hE
  have hc1 := hc.2.2.2 1 (by norm_num)
  have hX0 := (critical_suffix_state_join (s := s) hx0 c).1
  have ha : AnalyticAt ℂ (actualNativeSolution .upper) (x + criticalEndState x s c 0) := by
    rw [hX0]
    exact hc1.1
  have hh : actualNativeSolution .upper (x + criticalEndState x s c 0) = suffixCoordinate 0 0 := by
    rw [hX0, hc1.2.1, suffix_first_coordinate]
    norm_num [criticalCoordinate, criticalA]
    ring
  have hv : deriv (actualNativeSolution .upper) (x + criticalEndState x s c 0) =
      prefixAnchoredRoot (suffixReferenceRoot 0 σ 0) x (criticalEndState x s c 1) := by
    rw [hX0, hc1.2.2.1, critical_suffix_sheet_join hx0 hσH]
  obtain ⟨q₀, hq₀⟩ := hpiece 0 σ x hσH hσs hxt him (criticalEndState x s c)
    (by linarith) ha hh hv
  have hn₀ : ‖q₀‖ ≤ D + 10000 := by linarith [hq₀.1]
  let b₁ : PrefixState := q₀ ⟨1, by norm_num⟩
  have hb₁ : ‖b₁‖ ≤ D + 10000 := (q₀.norm_coe_le_norm _).trans hn₀
  have he₀ := actual_suffix_piece_end_jet hq₀
  have hv₁ : deriv (actualNativeSolution .upper) (x + b₁ 0) =
      prefixAnchoredRoot (suffixReferenceRoot 1 σ 0) x (b₁ 1) := by
    rw [← suffix_reference_join_zero hσH]
    exact he₀.2.2
  obtain ⟨q₁, hq₁⟩ := hpiece 1 σ x hσH hσs hxt him b₁ (by linarith)
    he₀.1 (he₀.2.1.trans suffix_coordinate_join_zero) hv₁
  have hn₁ : ‖q₁‖ ≤ D + 20000 := by linarith [hq₁.1]
  let b₂ : PrefixState := q₁ ⟨1, by norm_num⟩
  have hb₂ : ‖b₂‖ ≤ D + 20000 := (q₁.norm_coe_le_norm _).trans hn₁
  have he₁ := actual_suffix_piece_end_jet hq₁
  have hv₂ : deriv (actualNativeSolution .upper) (x + b₂ 0) =
      prefixAnchoredRoot (suffixReferenceRoot 2 σ 0) x (b₂ 1) := by
    rw [← suffix_reference_join_one hσH]
    exact he₁.2.2
  obtain ⟨q₂, hq₂⟩ := hpiece 2 σ x hσH hσs hxt him b₂ (by linarith)
    he₁.1 (he₁.2.1.trans suffix_coordinate_join_one) hv₂
  refine ⟨![q₀, q₁, q₂], hq₀.2.1, hq₁.2.1, hq₂.2.1, ?_, ?_⟩
  · intro i
    fin_cases i
    · change IsActualSuffixPiece 0 σ x (q₀ ⟨0, by norm_num⟩) q₀
      rw [hq₀.2.1]
      exact hq₀
    · change IsActualSuffixPiece 1 σ x (q₁ ⟨0, by norm_num⟩) q₁
      rw [hq₁.2.1]
      exact hq₁
    · change IsActualSuffixPiece 2 σ x (q₂ ⟨0, by norm_num⟩) q₂
      rw [hq₂.2.1]
      exact hq₂
  · exact (hq₂.2.2 1 (by norm_num)).2.1.trans suffix_final_coordinate



def sevenCurveX (x : ℂ) (p : Fin 3 → PrefixSpace) (c : PrefixSpace)
    (q : Fin 3 → PrefixSpace) : Fin 7 → ℝ → ℂ :=
  ![prefixCurveX x (p 0), prefixCurveX x (p 1), prefixCurveX x (p 2),
    criticalCurveX x criticalTimeConstant criticalEnergyConstant (criticalLogRadius ‖x‖) c,
    suffixCurveX x (q 0), suffixCurveX x (q 1), suffixCurveX x (q 2)]
def sevenCurveS (x s : ℂ) (p : Fin 3 → PrefixSpace) (c : PrefixSpace)
    (q : Fin 3 → PrefixSpace) : Fin 7 → ℝ → ℂ :=
  ![prefixCurveS s x (p 0), prefixCurveS s x (p 1), prefixCurveS s x (p 2),
    criticalCurveS x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
      (criticalLogRadius ‖x‖) c,
    suffixCurveS (criticalSigma x s) x (q 0), suffixCurveS (criticalSigma x s) x (q 1),
    suffixCurveS (criticalSigma x s) x (q 2)]
def sevenCurveV (x s : ℂ) (p : Fin 3 → PrefixSpace) (c : PrefixSpace)
    (q : Fin 3 → PrefixSpace) : Fin 7 → ℝ → ℂ :=
  ![prefixCurveV 0 s x (p 0), prefixCurveV 1 s x (p 1), prefixCurveV 2 s x (p 2),
    criticalCurveV x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
      (criticalLogRadius ‖x‖) c,
    suffixCurveV 0 (criticalSigma x s) x (q 0), suffixCurveV 1 (criticalSigma x s) x (q 1),
    suffixCurveV 2 (criticalSigma x s) x (q 2)]

def IsActualSevenPieceCycle (x s : ℂ) (p : Fin 3 → PrefixSpace) (c : PrefixSpace)
    (q : Fin 3 → PrefixSpace) : Prop :=
  p 0 ⟨0, by norm_num⟩ = 0 ∧
  p 1 ⟨0, by norm_num⟩ = p 0 ⟨1, by norm_num⟩ ∧
  p 2 ⟨0, by norm_num⟩ = p 1 ⟨1, by norm_num⟩ ∧
  (∀ i, ‖p i‖ ≤ 30000 ∧ IsActualPrefixPiece i s x (p i ⟨0, by norm_num⟩) (p i)) ∧
  IsActualCriticalPiece x s p c ∧
  q 0 ⟨0, by norm_num⟩ = criticalEndState x s c ∧
  q 1 ⟨0, by norm_num⟩ = q 0 ⟨1, by norm_num⟩ ∧
  q 2 ⟨0, by norm_num⟩ = q 1 ⟨1, by norm_num⟩ ∧
  ∀ i, IsActualSuffixPiece i (criticalSigma x s) x (q i ⟨0, by norm_num⟩) (q i)

lemma criticalVelocity_original (t : ℝ) : criticalVelocity = positivePieceVelocity 3 t := by
  have he : criticalCoordinate = positivePieceCoordinate 3 := funext criticalCoordinate_original
  have hh := criticalCoordinate_hasDerivAt t
  rw [he] at hh
  exact hh.unique (positivePieceCoordinate_hasDerivAt 3 t)

lemma seven_cycle_ordinary {x s : ℂ} {p : Fin 3 → PrefixSpace} {c : PrefixSpace}
    {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q) :
    ∀ (i : Fin 7) t, t ∈ Icc (0 : ℝ) 1 →
      AnalyticAt ℂ (actualNativeSolution .upper) (sevenCurveX x p c q i t) ∧
      actualNativeSolution .upper (sevenCurveX x p c q i t) = positivePieceCoordinate i t ∧
      deriv (actualNativeSolution .upper) (sevenCurveX x p c q i t) = sevenCurveV x s p c q i t ∧
      actualNativeEnergy .upper (sevenCurveX x p c q i t) = sevenCurveS x s p c q i t ∧
      sevenCurveX x p c q i t = sevenCurveX x p c q i 0 + ∫ u in (0 : ℝ)..t,
        positivePieceVelocity i u / sevenCurveV x s p c q i u ∧
      sevenCurveS x s p c q i t = sevenCurveS x s p c q i 0 + ∫ u in (0 : ℝ)..t,
        positivePieceVelocity i u * (-2 * sevenCurveV x s p c q i u / sevenCurveX x p c q i u +
          (784 / 625 : ℂ) / sevenCurveX x p c q i u ^ 4) := by
  intro i t ht
  obtain ⟨_, _, _, hp, hcrit, _, _, _, hq⟩ := hc
  fin_cases i
  · have hh := (hp 0).2.2.2 t ht
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.2⟩
  · have hh := (hp 1).2.2.2 t ht
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.2⟩
  · have hh := (hp 2).2.2.2 t ht
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.2⟩
  · have hh := hcrit.2.2.2 t ht
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨hh.1, hh.2.1.trans (criticalCoordinate_original t), hh.2.2.1,
      hh.2.2.2.1, ?_, ?_⟩
    · change criticalCurveX x criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c t = criticalCurveX x criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c 0 +
        ∫ u in (0 : ℝ)..t, positivePieceVelocity 3 u /
          criticalCurveV x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c u
      simpa only [criticalCurveD, ← criticalVelocity_original] using hh.2.2.2.2.1
    · change criticalCurveS x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c t =
        criticalCurveS x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c 0 +
        ∫ u in (0 : ℝ)..t, positivePieceVelocity 3 u *
          (-2 * criticalCurveV x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c u / criticalCurveX x criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c u +
            (784 / 625 : ℂ) / criticalCurveX x criticalTimeConstant criticalEnergyConstant
          (criticalLogRadius ‖x‖) c u ^ 4)
      simpa only [← criticalVelocity_original] using hh.2.2.2.2.2.1
  · have hh := (hq 0).2.2 t ht
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.2⟩
  · have hh := (hq 1).2.2 t ht
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.2⟩
  · have hh := (hq 2).2.2 t ht
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.2.1,
      hh.2.2.2.2.2.2.2.2⟩

lemma seven_cycle_join {x s : ℂ} (hx : x ≠ 0) {p : Fin 3 → PrefixSpace}
    {c : PrefixSpace} {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q) :
    ∀ i : Fin 6,
      sevenCurveX x p c q i.castSucc 1 = sevenCurveX x p c q i.succ 0 ∧
      sevenCurveS x s p c q i.castSucc 1 = sevenCurveS x s p c q i.succ 0 ∧
      sevenCurveV x s p c q i.castSucc 1 = sevenCurveV x s p c q i.succ 0 := by
  have hcfull := hc
  obtain ⟨_, hpj0, hpj1, _, hcrit, hq0, hqj0, hqj1, _⟩ := hc
  have hstate {f g : PrefixSpace} (hj : g ⟨0, by norm_num⟩ = f ⟨1, by norm_num⟩) :
      prefixCurveState f 1 = prefixCurveState g 0 := by
    rw [prefixCurveState_at _ (by norm_num), prefixCurveState_at _ (by norm_num), hj]
  have hX : ∀ i : Fin 6,
      sevenCurveX x p c q i.castSucc 1 = sevenCurveX x p c q i.succ 0 := by
    intro i
    fin_cases i
    · change prefixCurveX x (p 0) 1 = prefixCurveX x (p 1) 0
      simp only [prefixCurveX, hstate hpj0]
    · change prefixCurveX x (p 1) 1 = prefixCurveX x (p 2) 0
      simp only [prefixCurveX, hstate hpj1]
    · exact hcrit.2.1.symm
    · change _ = suffixCurveX x (q 0) 0
      dsimp only [suffixCurveX]
      rw [prefixCurveState_at _ (by norm_num), hq0]
      exact (critical_suffix_state_join (s := s) hx c).1.symm
    · change suffixCurveX x (q 0) 1 = suffixCurveX x (q 1) 0
      simp only [suffixCurveX, hstate hqj0]
    · change suffixCurveX x (q 1) 1 = suffixCurveX x (q 2) 0
      simp only [suffixCurveX, hstate hqj1]
  intro i
  refine ⟨hX i, ?_, ?_⟩
  · rw [← (seven_cycle_ordinary hcfull _ 1 (by norm_num)).2.2.2.1,
      ← (seven_cycle_ordinary hcfull _ 0 (by norm_num)).2.2.2.1, hX i]
  · rw [← (seven_cycle_ordinary hcfull _ 1 (by norm_num)).2.2.1,
      ← (seven_cycle_ordinary hcfull _ 0 (by norm_num)).2.2.1, hX i]

lemma seven_cycle_base {x s : ℂ} {p : Fin 3 → PrefixSpace} {c : PrefixSpace}
    {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q) :
    sevenCurveX x p c q 0 0 = x ∧ sevenCurveS x s p c q 0 0 = s := by
  change x + prefixCurveState (p 0) 0 0 = x ∧
    s + prefixCurveState (p 0) 0 1 / x = s
  rw [prefixCurveState_at _ (by norm_num), hc.1]
  simp

/-- All original fields, including small-index fallback and the weak same-constant
(169) matching, belong to the one tuple used below. -/
def HasOriginalMatchingData (w x : ℕ → ℂ) (N₀ : ℕ) : Prop :=
      (∀ n : ℕ, x n = windowPoint n (w n)) ∧
      (∀ n : ℕ, n < N₀ → w n = entryCenter) ∧
      (∀ n : ℕ, N₀ ≤ n →
        AnalyticAt ℂ (actualNativeSolution .upper) (x n) ∧ actualNativeSolution .upper (x n) = -4) ∧
      Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => deriv (actualNativeSolution .upper) (x n))
        atTop (𝓝 PainleveEntranceSequence.entranceSlope) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      Tendsto (fun n => x n * actualNativeEnergy .upper (x n))
        atTop (𝓝 entranceEnergyCoefficient) ∧
      Tendsto (fun n => windowScale n * (actualNativeEnergy .upper (x n)).im)
        atTop (𝓝 (24 / 5)) ∧
      (∀ m : ℝ, 0 < m → ∃ N₁ : ℕ, N₀ ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
        m < ‖x n‖ ∧ (x n).im < 0 ∧ |(x n).re| < Real.log ‖x n‖ ∧
        0 < (actualNativeEnergy .upper (x n)).im ∧
        1 < ‖x n * actualNativeEnergy .upper (x n)‖ ∧
        ‖x n * actualNativeEnergy .upper (x n)‖ < 10 ∧ actualNativeSolution .upper (x n) = -4) ∧
      Tendsto (fun n => (Real.log (windowScale n) : ℂ) *
        (x n * actualNativeEnergy .upper (x n) - entranceEnergyCoefficient)) atTop (𝓝 0) ∧
      Tendsto (fun n => (5 / 2 : ℂ) * x n *
        nativeLowerContourPeriod (actualNativeEnergy .upper (x n)) -
        24 * (Real.pi : ℂ) * I * (n : ℂ) +
        2 * I * (Real.sqrt 3 : ℂ) * (Real.log (n : ℝ) : ℂ)) atTop (𝓝 paper169Constant)

/-- No-input complete seven-piece producer; all entrance fields are retained. -/
theorem exists_actual_matched_seven_piece_cycles : ∃ (w x : ℕ → ℂ) (N₀ : ℕ),
    HasOriginalMatchingData w x N₀ ∧ ∃ N : ℕ, N₀ ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ (p : Fin 3 → PrefixSpace) (c : PrefixSpace) (q : Fin 3 → PrefixSpace),
        IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) p c q := by
  obtain ⟨δ, T, hδ, _, hCritical⟩ := exists_actual_critical_from_prefix
  obtain ⟨Tp, _, hTriple⟩ := exists_actual_three_piece_at_entrance
  obtain ⟨Tq, _, hSuffix⟩ := exists_actual_suffix_from_critical
  obtain ⟨w, x, N₀, hx, hfallback, hroot, hw, hd, hnorm, he, hi, h24, hlw, h169⟩ :=
    exists_actual_initial_period_matching
  have hs0 : Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) := by
    simpa only [hx] using actual_energy_zero w hw
  have hv : ∀ᶠ n in atTop, 0 < (deriv (actualNativeSolution .upper) (x n)).im := by
    have hc : 0 < entranceSlope.im := by simp [entranceSlope, Complex.div_im]
    exact (Complex.continuous_im.continuousAt.tendsto.comp hd).eventually_const_lt hc
  have hsSmall : ∀ᶠ n in atTop, ‖actualNativeEnergy .upper (x n)‖ ≤ min δ (1 / 200) := by
    exact (hs0.norm.eventually_lt_const
      (by simpa using lt_min hδ (by norm_num : (0 : ℝ) < 1 / 200))).mono (fun _ h => h.le)
  have hσ : ∀ᶠ n in atTop,
      4 / ‖x n‖ ≤ ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤ 32 / ‖x n‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤
        2 * (criticalSigma (x n) (actualNativeEnergy .upper (x n))).im := by
    simpa only [hx] using critical_actual_sigma_sector w hw
  have hLower : ∀ᶠ n in atTop, (x n).im ≤ -‖x n‖ / 2 := by
    simpa only [hx] using critical_actual_lower_half w hw
  obtain ⟨N₁, _, hN₁⟩ := h24 1 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hsSmall.and ((hnorm.eventually_ge_atTop (max T (max Tp (max Tq 100000)))).and
      (hσ.and (hLower.and hv))))
  refine ⟨w, x, N₀, ⟨hx, hfallback, hroot, hw, hd, hnorm, he, hi, h24, hlw, h169⟩,
    max N₀ (max N₁ N₂), le_max_left _ _, ?_⟩
  intro n hn
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hs, hlarge, hσn, hln, hvn⟩ := hN₂ n hn₂
  obtain ⟨_, _, _, hsim, _, hxs, _⟩ := hN₁ n hn₁
  have hsδ : ‖actualNativeEnergy .upper (x n)‖ ≤ δ := hs.trans (min_le_left _ _)
  have hsp : ‖actualNativeEnergy .upper (x n)‖ ≤ 1 / 200 := hs.trans (min_le_right _ _)
  have hxT : T ≤ ‖x n‖ := (le_max_left _ _).trans hlarge
  have hxTp : Tp ≤ ‖x n‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hxTq : Tq ≤ ‖x n‖ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))
  have hxbig : 100000 ≤ ‖x n‖ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))
  have hsH : actualNativeEnergy .upper (x n) ∈ note9FullDomain := ⟨hsim, by linarith⟩
  have hIm : (x n).im < -40001 := by linarith
  have hsheet := actual_positive_entrance_sheet (hroot n hn₀).2 hsim hvn
  obtain ⟨p, hp0, hj0, hj1, hq, _⟩ := hTriple _ _ hsH hsp hxTp hIm
    (hroot n hn₀).1 (hroot n hn₀).2 hsheet
  obtain ⟨c, hc⟩ := hCritical _ _ hsim.le hsδ hxT hxs.le hln
    hσn.1 hσn.2.1 hσn.2.2 p hp0 hj0 hj1 hq
  have hxp : 0 < ‖x n‖ := by linarith
  have hσsmall : ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤ 1 / 200 := by
    apply hσn.2.1.trans
    apply (div_le_iff₀ hxp).mpr
    linarith
  have hσH : criticalSigma (x n) (actualNativeEnergy .upper (x n)) ∈ note9FullDomain :=
    ⟨by
      have hh : 0 < 4 / ‖x n‖ := by positivity
      linarith [hσn.1, hσn.2.2], by linarith⟩
  obtain ⟨q, hq0, hqj0, hqj1, hqq, _⟩ := hSuffix _ _ hσH hσsmall hxTq hln p c hc
  exact ⟨p, c, q, hp0, hj0, hj1, hq, hc, hq0, hqj0, hqj1, hqq⟩



/-- The principal sqrt factor yields this bound without a smallness premise. -/
lemma anchored_root_difference_reference {r x : ℂ} (hr : r ≠ 0) (hx : x ≠ 0) (B : ℂ) :
    ‖prefixAnchoredRoot r x B - r‖ ≤ ‖B‖ / (‖x‖ * ‖r‖) := by
  have hf : ‖prefixRootFactor (B / (x * r ^ 2)) - 1‖ ≤ ‖B / (x * r ^ 2)‖ := by
    simpa only [prefixRootFactor, sub_neg_eq_add, norm_neg] using
      complex_sqrt_sub_one_norm (-(B / (x * r ^ 2)))
  have he : prefixAnchoredRoot r x B - r = r * (prefixRootFactor (B / (x * r ^ 2)) - 1) := by
    unfold prefixAnchoredRoot
    ring
  rw [he, norm_mul]
  calc
    _ ≤ ‖r‖ * ‖B / (x * r ^ 2)‖ := mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ = _ := by rw [norm_div, norm_mul, norm_pow]; field_simp

lemma critical_reference_sqrt_rho_lower {x σ : ℂ} (hx : 0 < ‖x‖)
    (hσlo : 4 / ‖x‖ ≤ ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / Real.sqrt ‖x‖ ≤ ‖criticalReferenceRoot σ t‖ := by
  have hσ : 0 < ‖σ‖ := lt_of_lt_of_le (by positivity) hσlo
  have hw := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hw2 : criticalWeight ‖σ‖ t ^ 2 = ‖criticalCoordinate t‖ ^ 2 + ‖σ‖ := by
    exact Real.sq_sqrt (by positivity)
  have hr := norm_nonneg (criticalReferenceRoot σ t)
  have hwp := criticalWeight_pos (t := t) hσ
  have hσlo' : 4 * (1 / ‖x‖) ≤ ‖σ‖ := by simpa only [mul_one_div] using hσlo
  have hr2 : 1 / ‖x‖ ≤ ‖criticalReferenceRoot σ t‖ ^ 2 := by
    nlinarith [hσlo', sq_nonneg ‖criticalCoordinate t‖,
      mul_nonneg (by linarith : 0 ≤ ‖criticalReferenceRoot σ t‖ - criticalWeight ‖σ‖ t / 2)
        (by positivity : 0 ≤ ‖criticalReferenceRoot σ t‖ + criticalWeight ‖σ‖ t / 2)]
  have hs := Real.sq_sqrt hx.le
  have hsp := Real.sqrt_pos.mpr hx
  have hmul := mul_le_mul_of_nonneg_right hr2 hx.le
  have hinv : (1 / ‖x‖) * ‖x‖ = 1 := by field_simp
  rw [hinv] at hmul
  have hprod : 1 ≤ ‖criticalReferenceRoot σ t‖ * Real.sqrt ‖x‖ := by
    nlinarith [sq_nonneg (‖criticalReferenceRoot σ t‖ * Real.sqrt ‖x‖),
      mul_nonneg hr hsp.le]
  exact (div_le_iff₀ hsp).mpr (by simpa using hprod)

def criticalRootError (ρ : ℝ) : ℝ :=
  (24 + criticalEnergyConstant * criticalLogRadius ρ / (2 * ρ)) / Real.sqrt ρ

def sevenRootError (ρ : ℝ) : ℝ :=
  602000 / ρ + 20 * suffixRadius ρ / ρ + criticalRootError ρ

lemma critical_root_error_bound {x s : ℂ} {p : Fin 3 → PrefixSpace} {c : PrefixSpace}
    (hc : IsActualCriticalPiece x s p c) (hx : 0 < ‖x‖)
    (hσlo : 4 / ‖x‖ ≤ ‖criticalSigma x s‖)
    (hsector : ‖criticalSigma x s‖ ≤ 2 * (criticalSigma x s).im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖criticalCurveV x (criticalSigma x s) criticalTimeConstant criticalEnergyConstant
        (criticalLogRadius ‖x‖) c t - criticalReferenceRoot (criticalSigma x s) t‖ ≤
      criticalRootError ‖x‖ := by
  let Δ := criticalEnergyProfile x t +
    criticalCurveState x criticalTimeConstant criticalEnergyConstant (criticalLogRadius ‖x‖) c t 1
  have hs := critical_reference_sqrt_rho_lower hx hσlo hsector ht
  have hsp : 0 < Real.sqrt ‖x‖ := Real.sqrt_pos.mpr hx
  have hr : criticalReferenceRoot (criticalSigma x s) t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hs)
  have hcE := (hc.2.2.2 t ht).2.2.2.2.2.2.2
  have hE : ‖criticalCurveState x criticalTimeConstant criticalEnergyConstant
      (criticalLogRadius ‖x‖) c t 1‖ ≤
        criticalEnergyConstant * criticalLogRadius ‖x‖ / (2 * ‖x‖ ^ 2) := by
    simpa only [criticalCurveS, add_sub_cancel_left] using hcE
  have hg : ‖criticalEnergyProfile x t‖ ≤ 24 / ‖x‖ := by
    apply (criticalEnergyProfile_bound x ht).trans
    apply div_le_div_of_nonneg_right _ hx.le
    nlinarith [criticalCoordinate_norm_le ht, norm_nonneg (criticalCoordinate t)]
  have hΔ : ‖Δ‖ ≤ 24 / ‖x‖ +
      criticalEnergyConstant * criticalLogRadius ‖x‖ / (2 * ‖x‖ ^ 2) :=
    (norm_add_le _ _).trans (add_le_add hg hE)
  have hh := anchored_root_difference_reference hr (x := (1 : ℂ)) (by norm_num) Δ
  simp only [norm_one, one_mul] at hh
  change ‖prefixAnchoredRoot (criticalReferenceRoot (criticalSigma x s) t) 1 Δ -
    criticalReferenceRoot (criticalSigma x s) t‖ ≤ _
  apply hh.trans
  calc
    _ ≤ ‖Δ‖ / (1 / Real.sqrt ‖x‖) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hs
    _ ≤ (24 / ‖x‖ + criticalEnergyConstant * criticalLogRadius ‖x‖ /
        (2 * ‖x‖ ^ 2)) / (1 / Real.sqrt ‖x‖) := by gcongr
    _ = criticalRootError ‖x‖ := by
      unfold criticalRootError
      field_simp
      rw [Real.sq_sqrt hx.le]
      ring



lemma criticalRootError_tendsto : Tendsto criticalRootError atTop (𝓝 0) := by
  have hlog : Tendsto (fun ρ : ℝ => Real.log ρ / ρ) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hnum := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).add hlog).const_mul
    (criticalEnergyConstant / 2)).const_add 24
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop
  have hh := hnum.mul hinv
  simpa only [zero_add, mul_zero, add_zero] using hh.congr (fun ρ => by
    dsimp [criticalRootError, criticalLogRadius]
    ring)

lemma sevenRootError_tendsto : Tendsto sevenRootError atTop (𝓝 0) := by
  have hh := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 602000).add
    (suffixRadius_div_tendsto.const_mul 20)).add criticalRootError_tendsto
  simpa only [mul_zero, zero_add] using hh.congr (fun ρ => by
    dsimp [sevenRootError]
    ring)

lemma seven_root_error_nonneg {ρ : ℝ} (hρ : 1 ≤ ρ) : 0 ≤ sevenRootError ρ := by
  have hL : 0 ≤ criticalLogRadius ρ := by
    dsimp [criticalLogRadius]
    linarith [Real.log_nonneg hρ]
  have hR := suffixRadius_nonneg hρ
  unfold sevenRootError criticalRootError
  have hKE : 0 ≤ criticalEnergyConstant := by norm_num [criticalEnergyConstant]
  positivity

lemma seven_suffix_norm_bound {x s : ℂ} {p : Fin 3 → PrefixSpace} {c : PrefixSpace}
    {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q)
    (hx : 0 < ‖x‖) (hL : 1 ≤ criticalLogRadius ‖x‖)
    (hE : criticalEnergyConstant * criticalLogRadius ‖x‖ / (2 * ‖x‖) ≤ 1) :
    ∀ i, ‖q i‖ ≤ suffixRadius ‖x‖ := by
  obtain ⟨_, _, _, _, hcrit, hq0, hj0, hj1, hq⟩ := hc
  let D := criticalTimeConstant * criticalLogRadius ‖x‖ / 2 + 13
  have hb : ‖criticalEndState x s c‖ ≤ D := criticalEndState_bound hcrit hx hL hE
  have hn0 : ‖q 0‖ ≤ D + 10000 := by linarith [(hq 0).1, hq0 ▸ hb]
  have hn1 : ‖q 1‖ ≤ D + 20000 := by
    have hi : ‖q 1 ⟨0, by norm_num⟩‖ ≤ D + 10000 :=
      hj0 ▸ ((q 0).norm_coe_le_norm _).trans hn0
    linarith [(hq 1).1]
  have hn2 : ‖q 2‖ ≤ D + 30000 := by
    have hi : ‖q 2 ⟨0, by norm_num⟩‖ ≤ D + 20000 :=
      hj1 ▸ ((q 1).norm_coe_le_norm _).trans hn1
    linarith [(hq 2).1]
  have hbudget : D + 30000 ≤ suffixRadius ‖x‖ := by
    have hka : 0 ≤ criticalTimeConstant * criticalLogRadius ‖x‖ := by
      norm_num [criticalTimeConstant]; positivity
    dsimp [D, suffixRadius]
    linarith
  intro i
  fin_cases i
  · change ‖q 0‖ ≤ _; linarith
  · change ‖q 1‖ ≤ _; linarith
  · change ‖q 2‖ ≤ _; linarith

lemma seven_cycle_displacement {x s : ℂ} {p : Fin 3 → PrefixSpace} {c : PrefixSpace}
    {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q)
    (hx : 0 < ‖x‖) (hL : 1 ≤ criticalLogRadius ‖x‖)
    (hE : criticalEnergyConstant * criticalLogRadius ‖x‖ / (2 * ‖x‖) ≤ 1) :
    ∀ (i : Fin 7) t, t ∈ Icc (0 : ℝ) 1 →
      ‖sevenCurveX x p c q i t - x‖ ≤ suffixRadius ‖x‖ := by
  have hnq := seven_suffix_norm_bound hc hx hL hE
  have hnR : 30000 ≤ suffixRadius ‖x‖ := by
    have hl : 0 ≤ criticalTimeConstant * criticalLogRadius ‖x‖ := by
      norm_num [criticalTimeConstant]; positivity
    dsimp [suffixRadius]
    linarith
  intro i t ht
  fin_cases i
  · exact ((prefixCurve_displacement_bound (hc.2.2.2.1 0).1 s x t).1).trans hnR
  · exact ((prefixCurve_displacement_bound (hc.2.2.2.1 1).1 s x t).1).trans hnR
  · exact ((prefixCurve_displacement_bound (hc.2.2.2.1 2).1 s x t).1).trans hnR
  · have hh := (hc.2.2.2.2.1.2.2.2 t ht).2.2.2.2.2.2.1
    have hl : 0 ≤ criticalTimeConstant * criticalLogRadius ‖x‖ := by
      norm_num [criticalTimeConstant]; positivity
    change ‖criticalCurveX x criticalTimeConstant criticalEnergyConstant
      (criticalLogRadius ‖x‖) c t - x‖ ≤ suffixRadius ‖x‖
    dsimp [suffixRadius]
    linarith
  · change ‖x + prefixCurveState (q 0) t 0 - x‖ ≤ _
    rw [add_sub_cancel_left]
    exact (norm_le_pi_norm (prefixCurveState (q 0) t) 0).trans
      ((prefixCurveState_norm _ _).trans (hnq 0))
  · change ‖x + prefixCurveState (q 1) t 0 - x‖ ≤ _
    rw [add_sub_cancel_left]
    exact (norm_le_pi_norm (prefixCurveState (q 1) t) 0).trans
      ((prefixCurveState_norm _ _).trans (hnq 1))
  · change ‖x + prefixCurveState (q 2) t 0 - x‖ ≤ _
    rw [add_sub_cancel_left]
    exact (norm_le_pi_norm (prefixCurveState (q 2) t) 0).trans
      ((prefixCurveState_norm _ _).trans (hnq 2))

set_option maxHeartbeats 1000000 in
-- The weighted critical estimate and the finite cases are elaborated together.
/-- Uniform actual-to-static root comparison uses the weighted critical lower root. -/
theorem exists_seven_root_comparison : ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
    ∀ s x : ℂ, 0 ≤ s.im → ‖s‖ ≤ δ → ‖x * s‖ ≤ 10 → T ≤ ‖x‖ →
      4 / ‖x‖ ≤ ‖criticalSigma x s‖ →
      ‖criticalSigma x s‖ ≤ 32 / ‖x‖ →
      ‖criticalSigma x s‖ ≤ 2 * (criticalSigma x s).im →
      ∀ (p : Fin 3 → PrefixSpace) (c : PrefixSpace) (q : Fin 3 → PrefixSpace),
        IsActualSevenPieceCycle x s p c q → ∀ (i : Fin 7) t, t ∈ Icc (0 : ℝ) 1 →
          ‖sevenCurveV x s p c q i t - positivePieceRoot i (criticalSigma x s) t‖ ≤
            sevenRootError ‖x‖ := by
  obtain ⟨δv, Tv, hδv, hTv, hvel⟩ := exists_prefix_velocity_zero_bound
  obtain ⟨δr, hδr, hδrsmall, hrlip⟩ := exists_prefix_static_root_lip
  obtain ⟨Ts, _, hseed⟩ := exists_critical_suffix_seed_threshold
  let T := max Tv (max Ts (32 / δr + 2000000))
  refine ⟨δv, T, hδv, hTv.trans_le (le_max_left _ _), ?_⟩
  intro s x hsIm hs hxs hx hσlo hσhi hσsector p c q hc i t ht
  have hxv : Tv ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxs' : Ts ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxr : 32 / δr + 2000000 ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hρ, hL, hE⟩ := hseed ‖x‖ hxs'
  have hxp : 0 < ‖x‖ := by linarith
  have hσr : ‖criticalSigma x s‖ ≤ δr := by
    apply hσhi.trans
    apply (div_le_iff₀ hxp).mpr
    have hh := (div_le_iff₀ hδr).mp (show 32 / δr ≤ ‖x‖ by linarith)
    nlinarith
  have hσp : 0 ≤ (criticalSigma x s).im := by
    linarith [norm_nonneg (criticalSigma x s)]
  have hσsmall : ‖criticalSigma x s‖ ≤ 1 / 200 := hσr.trans hδrsmall
  have hRn := suffixRadius_nonneg (by linarith : 1 ≤ ‖x‖)
  have hEn : 0 ≤ criticalRootError ‖x‖ := by
    unfold criticalRootError
    have hl : 0 ≤ criticalEnergyConstant * criticalLogRadius ‖x‖ := by
      norm_num [criticalEnergyConstant]; positivity
    positivity
  have hp (j : Fin 3) :
      ‖prefixCurveV j s x (p j) t - prefixReferenceRoot j (criticalSigma x s) t‖ ≤
        602000 / ‖x‖ := by
    have h1 := hvel s x hsIm hs hxv hxs j (p j) (hc.2.2.2.1 j).1 t ht
    have h2 := hrlip (criticalSigma x s) hσp hσr j t ht
    have hh := norm_sub_le_norm_sub_add_norm_sub (prefixCurveV j s x (p j) t)
      (prefixReferenceRoot j 0 t) (prefixReferenceRoot j (criticalSigma x s) t)
    rw [norm_sub_rev (prefixReferenceRoot j 0 t)] at hh
    have he := mul_le_mul_of_nonneg_left hσhi (by norm_num : (0 : ℝ) ≤ 20)
    calc
      _ ≤ 601000 / ‖x‖ + 20 * (32 / ‖x‖) := hh.trans (add_le_add h1 (h2.trans he))
      _ = 601640 / ‖x‖ := by ring
      _ ≤ 602000 / ‖x‖ := by gcongr; norm_num
  have hq (j : Fin 3) :
      ‖suffixCurveV j (criticalSigma x s) x (q j) t -
        suffixReferenceRoot j (criticalSigma x s) t‖ ≤ 20 * suffixRadius ‖x‖ / ‖x‖ := by
    have hr := suffix_reference_norm_lower j hσsmall ht
    have hrn : suffixReferenceRoot j (criticalSigma x s) t ≠ 0 :=
      norm_pos_iff.mp (by linarith)
    have hn : ‖prefixCurveState (q j) t 1‖ ≤ suffixRadius ‖x‖ :=
      (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm _ _).trans
        (seven_suffix_norm_bound hc hxp hL hE j))
    apply (anchored_root_difference_reference hrn (norm_pos_iff.mp hxp) _).trans
    apply (div_le_iff₀ (mul_pos hxp (norm_pos_iff.mpr hrn))).mpr
    have hp' := mul_le_mul_of_nonneg_left hr hRn
    have he : (20 * suffixRadius ‖x‖ / ‖x‖) *
        (‖x‖ * ‖suffixReferenceRoot j (criticalSigma x s) t‖) =
          20 * suffixRadius ‖x‖ * ‖suffixReferenceRoot j (criticalSigma x s) t‖ := by
      field_simp
    rw [he]
    nlinarith
  have hposR : 0 ≤ 20 * suffixRadius ‖x‖ / ‖x‖ := by positivity
  have hpos0 : 0 ≤ 602000 / ‖x‖ := by positivity
  fin_cases i
  · exact (hp 0).trans (by unfold sevenRootError; linarith)
  · exact (hp 1).trans (by unfold sevenRootError; linarith)
  · exact (hp 2).trans (by unfold sevenRootError; linarith)
  · have hh := critical_root_error_bound hc.2.2.2.2.1 hxp hσlo hσsector ht
    rw [criticalReferenceRoot_original] at hh
    exact hh.trans (by unfold sevenRootError; linarith)
  · exact (hq 0).trans (by unfold sevenRootError; linarith)
  · exact (hq 1).trans (by unfold sevenRootError; linarith)
  · exact (hq 2).trans (by unfold sevenRootError; linarith)



lemma seven_static_root_norm (i : Fin 7) {σ : ℂ} (hσ : ‖σ‖ ≤ 1 / 200)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖positivePieceRoot i σ t‖ ≤ 20 := by
  have hcrit : ‖criticalReferenceRoot σ t‖ ≤ 20 := by
    have hg := criticalCoordinate_norm_le ht
    have hh : ‖nativeCubic (criticalCoordinate t) σ‖ ≤
        ‖criticalCoordinate t‖ ^ 3 / 3 + ‖criticalCoordinate t‖ ^ 2 + ‖σ‖ := by
      unfold nativeCubic
      apply (norm_add_le _ _).trans
      gcongr
      calc
        _ ≤ ‖criticalCoordinate t ^ 3 / 3‖ + ‖criticalCoordinate t ^ 2‖ := norm_add_le _ _
        _ = _ := by rw [norm_div, norm_pow, norm_pow]; norm_num
    have hc : ‖criticalCoordinate t‖ ^ 3 / 3 + ‖criticalCoordinate t‖ ^ 2 + ‖σ‖ ≤
        (2 : ℝ) ^ 3 / 3 + 2 ^ 2 + 1 / 200 := by gcongr
    have hr2 : criticalReferenceRoot σ t ^ 2 = nativeCubic (criticalCoordinate t) σ :=
      criticalReferenceRoot_square σ t
    rw [← hr2, norm_pow] at hh
    nlinarith [norm_nonneg (criticalReferenceRoot σ t)]
  fin_cases i
  · exact prefixReferenceRoot_norm_upper 0 hσ ht
  · exact prefixReferenceRoot_norm_upper 1 hσ ht
  · exact prefixReferenceRoot_norm_upper 2 hσ ht
  · change ‖positivePieceRoot (3 : Fin 7) σ t‖ ≤ 20
    rw [← criticalReferenceRoot_original]
    exact hcrit
  · exact suffixReferenceRoot_norm_upper 0 hσ ht
  · exact suffixReferenceRoot_norm_upper 1 hσ ht
  · exact suffixReferenceRoot_norm_upper 2 hσ ht

lemma seven_velocity_norm (i : Fin 7) (t : ℝ) : ‖positivePieceVelocity i t‖ ≤ 30 := by
  have hc : ‖criticalVelocity‖ ≤ 30 := by
    rw [criticalVelocity, Complex.norm_def]
    apply Real.sqrt_le_iff.mpr
    norm_num [Complex.normSq_apply]
  fin_cases i
  · exact prefixVelocity_norm_upper 0 t
  · exact prefixVelocity_norm_upper 1 t
  · exact prefixVelocity_norm_upper 2 t
  · change ‖positivePieceVelocity (3 : Fin 7) t‖ ≤ 30
    rw [← criticalVelocity_original]
    exact hc
  · exact suffixVelocity_norm_upper 0 t
  · exact suffixVelocity_norm_upper 1 t
  · exact suffixVelocity_norm_upper 2 t

/-- The forcing is estimated on the true moving time curve, before any period is substituted. -/
lemma scaled_flux_integrand_bound {x A V r v : ℂ} {R e : ℝ}
    (hx : 1 ≤ ‖x‖) (_hR : 0 ≤ R) (he : 0 ≤ e)
    (hA : ‖A‖ ≤ R) (hAl : ‖A‖ ≤ ‖x‖ / 2)
    (hV : ‖V - r‖ ≤ e) (hr : ‖r‖ ≤ 20) (hv : ‖v‖ ≤ 30) :
    ‖x * (v * (-2 * V / (x + A) + (784 / 625 : ℂ) / (x + A) ^ 4)) + 2 * (r * v)‖ ≤
      120 * e + 4800 * R / ‖x‖ + 960 / ‖x‖ ^ 3 := by
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hInv := critical_shift_inverse_bound hxp hAl
  have hDif := critical_shift_inverse_difference hxp hAl
    (show ‖(0 : ℂ)‖ ≤ ‖x‖ / 2 by simp only [norm_zero]; positivity)
  simp only [add_zero, sub_zero] at hDif
  have hDif' : ‖(x + A)⁻¹ - x⁻¹‖ ≤ 4 * R / ‖x‖ ^ 2 :=
    hDif.trans (by gcongr)
  have hX0 : x + A ≠ 0 := by
    have hh := norm_sub_norm_le x (-A)
    rw [norm_neg, sub_neg_eq_add] at hh
    exact norm_pos_iff.mp (by linarith)
  have hid : x * (v * (-2 * V / (x + A) + (784 / 625 : ℂ) / (x + A) ^ 4)) +
      2 * (r * v) = x * (v * (-2 * ((V - r) * (x + A)⁻¹ +
        r * ((x + A)⁻¹ - x⁻¹)) + (784 / 625 : ℂ) * ((x + A)⁻¹) ^ 4)) := by
    simp only [div_eq_mul_inv, inv_pow]
    field_simp [hx0, hX0]
    ring
  rw [hid, norm_mul, norm_mul]
  have hb : ‖-2 * ((V - r) * (x + A)⁻¹ + r * ((x + A)⁻¹ - x⁻¹)) +
      (784 / 625 : ℂ) * ((x + A)⁻¹) ^ 4‖ ≤
      2 * (e * (2 / ‖x‖) + 20 * (4 * R / ‖x‖ ^ 2)) + 2 * (2 / ‖x‖) ^ 4 := by
    calc
      _ ≤ ‖-2 * ((V - r) * (x + A)⁻¹ + r * ((x + A)⁻¹ - x⁻¹))‖ +
          ‖(784 / 625 : ℂ) * ((x + A)⁻¹) ^ 4‖ := norm_add_le _ _
      _ = 2 * ‖(V - r) * (x + A)⁻¹ + r * ((x + A)⁻¹ - x⁻¹)‖ +
          (784 / 625 : ℝ) * ‖(x + A)⁻¹‖ ^ 4 := by
        simp only [norm_mul, norm_pow]
        norm_num
      _ ≤ 2 * (‖V - r‖ * ‖(x + A)⁻¹‖ + ‖r‖ * ‖(x + A)⁻¹ - x⁻¹‖) +
          (784 / 625 : ℝ) * ‖(x + A)⁻¹‖ ^ 4 := by
        gcongr
        simpa only [norm_mul] using norm_add_le ((V - r) * (x + A)⁻¹)
          (r * ((x + A)⁻¹ - x⁻¹))
      _ ≤ _ := by
        have hf : (784 / 625 : ℝ) ≤ 2 := by norm_num
        gcongr
  calc
    _ ≤ ‖x‖ * (30 * (2 * (e * (2 / ‖x‖) + 20 * (4 * R / ‖x‖ ^ 2)) +
        2 * (2 / ‖x‖) ^ 4)) := by gcongr
    _ = _ := by field_simp; ring

def sevenFluxError (ρ : ℝ) : ℝ :=
  7 * (120 * sevenRootError ρ + 4800 * suffixRadius ρ / ρ + 960 / ρ ^ 3)

lemma sevenFluxError_tendsto : Tendsto sevenFluxError atTop (𝓝 0) := by
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3
  have hh := (((sevenRootError_tendsto.const_mul 120).add
    (suffixRadius_div_tendsto.const_mul 4800)).add (hi.const_mul 960)).const_mul 7
  simpa only [mul_zero, zero_add, zero_pow (by norm_num : 3 ≠ 0)] using
    hh.congr (fun ρ => by dsimp [sevenFluxError]; simp only [inv_pow]; ring)

def sevenFlux (x s : ℂ) (p : Fin 3 → PrefixSpace) (c : PrefixSpace)
    (q : Fin 3 → PrefixSpace) (i : Fin 7) (t : ℝ) : ℂ :=
  positivePieceVelocity i t * (-2 * sevenCurveV x s p c q i t / sevenCurveX x p c q i t +
    (784 / 625 : ℂ) / sevenCurveX x p c q i t ^ 4)

lemma seven_cycle_telescoping {x s : ℂ} (hx : x ≠ 0) {p : Fin 3 → PrefixSpace}
    {c : PrefixSpace} {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q) :
    sevenCurveS x s p c q 6 1 - s = ∑ i : Fin 7, ∫ t in (0 : ℝ)..1, sevenFlux x s p c q i t := by
  have h (i : Fin 7) := (seven_cycle_ordinary hc i 1 (by norm_num)).2.2.2.2.2
  have j (i : Fin 6) := (seven_cycle_join hx hc i).2.1
  have hb := (seven_cycle_base hc).2
  have j0 : sevenCurveS x s p c q 0 1 = sevenCurveS x s p c q 1 0 := j 0
  have j1 : sevenCurveS x s p c q 1 1 = sevenCurveS x s p c q 2 0 := j 1
  have j2 : sevenCurveS x s p c q 2 1 = sevenCurveS x s p c q 3 0 := j 2
  have j3 : sevenCurveS x s p c q 3 1 = sevenCurveS x s p c q 4 0 := j 3
  have j4 : sevenCurveS x s p c q 4 1 = sevenCurveS x s p c q 5 0 := j 4
  have j5 : sevenCurveS x s p c q 5 1 = sevenCurveS x s p c q 6 0 := j 5
  simp only [Fin.sum_univ_succ]
  change _ = (∫ t in (0 : ℝ)..1, sevenFlux x s p c q 0 t) +
    ((∫ t in (0 : ℝ)..1, sevenFlux x s p c q 1 t) +
    ((∫ t in (0 : ℝ)..1, sevenFlux x s p c q 2 t) +
    ((∫ t in (0 : ℝ)..1, sevenFlux x s p c q 3 t) +
    ((∫ t in (0 : ℝ)..1, sevenFlux x s p c q 4 t) +
    ((∫ t in (0 : ℝ)..1, sevenFlux x s p c q 5 t) +
    ((∫ t in (0 : ℝ)..1, sevenFlux x s p c q 6 t) + 0))))))
  dsimp only [sevenFlux]
  linear_combination h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 -
    j0 - j1 - j2 - j3 - j4 - j5 + hb



lemma sevenCurveX_continuous (x : ℂ) (p : Fin 3 → PrefixSpace) (c : PrefixSpace)
    (q : Fin 3 → PrefixSpace) (i : Fin 7) : Continuous (sevenCurveX x p c q i) := by
  fin_cases i
  · exact prefixCurveX_continuous _ _
  · exact prefixCurveX_continuous _ _
  · exact prefixCurveX_continuous _ _
  · exact criticalCurveX_continuous _ _ _ _ _
  · exact suffixCurveX_continuous _ _
  · exact suffixCurveX_continuous _ _
  · exact suffixCurveX_continuous _ _

lemma seven_velocity_continuous (i : Fin 7) : Continuous (positivePieceVelocity i) :=
  (fullPieceVelocity_continuous (positivePieceIndex i)).neg.comp
    (continuous_const.sub continuous_id)

lemma seven_reference_continuousOn (i : Fin 7) {σ : ℂ} (hσ : σ ∈ note9FullDomain) :
    ContinuousOn (positivePieceRoot i σ) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hp : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : HasDerivAt (fun q : ℝ => 1 - q) (-1) t := (hasDerivAt_id t).const_sub 1
  exact (((fullPieceRoot_time_hasDerivAt (positivePieceIndex i) hσ hp).scomp
    t hd).neg).continuousAt.continuousWithinAt

lemma seven_actual_velocity_continuousOn {x s : ℂ} {p : Fin 3 → PrefixSpace}
    {c : PrefixSpace} {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q)
    (i : Fin 7) : ContinuousOn (sevenCurveV x s p c q i) (Icc (0 : ℝ) 1) := by
  have hh : ContinuousOn (fun t => deriv (actualNativeSolution .upper)
      (sevenCurveX x p c q i t)) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((seven_cycle_ordinary hc i t ht).1.deriv.continuousAt.comp
      (f := sevenCurveX x p c q i)
      (sevenCurveX_continuous x p c q i).continuousAt).continuousWithinAt
  apply hh.congr
  intro t ht
  exact (seven_cycle_ordinary hc i t ht).2.2.1.symm

lemma seven_flux_integrable {x s : ℂ} {p : Fin 3 → PrefixSpace} {c : PrefixSpace}
    {q : Fin 3 → PrefixSpace} (hc : IsActualSevenPieceCycle x s p c q) (i : Fin 7)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, sevenCurveX x p c q i t ≠ 0) :
    IntervalIntegrable (sevenFlux x s p c q i) volume 0 1 := by
  have hv := seven_actual_velocity_continuousOn hc i
  have hx := (sevenCurveX_continuous x p c q i).continuousOn (s := Icc (0 : ℝ) 1)
  have hcf : ContinuousOn (sevenFlux x s p c q i) (Icc (0 : ℝ) 1) :=
    (seven_velocity_continuous i).continuousOn.mul
      (((continuousOn_const.mul hv).div hx hX).add
        (continuousOn_const.div (hx.pow 4) (fun t ht => pow_ne_zero 4 (hX t ht))))
  exact hcf.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)

set_option maxHeartbeats 1000000 in
-- Finite actual integrals are compared before invoking a static period limit.
theorem exists_seven_flux_comparison : ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
    ∀ s x : ℂ, 0 ≤ s.im → ‖s‖ ≤ δ → ‖x * s‖ ≤ 10 → T ≤ ‖x‖ →
      4 / ‖x‖ ≤ ‖criticalSigma x s‖ →
      ‖criticalSigma x s‖ ≤ 32 / ‖x‖ →
      ‖criticalSigma x s‖ ≤ 2 * (criticalSigma x s).im →
      criticalSigma x s ∈ note9FullDomain → ‖criticalSigma x s‖ ≤ 1 / 200 →
      ∀ (p : Fin 3 → PrefixSpace) (c : PrefixSpace) (q : Fin 3 → PrefixSpace),
        IsActualSevenPieceCycle x s p c q →
          ‖x * (sevenCurveS x s p c q 6 1 - s) +
            2 * positiveNote9Period (criticalSigma x s)‖ ≤ sevenFluxError ‖x‖ := by
  obtain ⟨δ, Tr, hδ, hTr, hroots⟩ := exists_seven_root_comparison
  obtain ⟨Ts, _, hseed⟩ := exists_critical_suffix_seed_threshold
  obtain ⟨Tf, _, hfield⟩ := exists_log_suffix_field
  refine ⟨δ, max Tr (max Ts Tf), hδ, hTr.trans_le (le_max_left _ _), ?_⟩
  intro s x hsIm hs hxs hx hσlo hσhi hsector hσH hσsmall p c q hc
  have hxTr : Tr ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxTs : Ts ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxTf : Tf ≤ ‖x‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hρ, hL, hE⟩ := hseed ‖x‖ hxTs
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hRquarter := (hfield 0 (criticalSigma x s) x hσH hσsmall hxTf).2.2.2.2.1
  have hdisp := seven_cycle_displacement hc hxp hL hE
  have hroot := hroots s x hsIm hs hxs hxTr hσlo hσhi hsector p c q hc
  have hXn (i : Fin 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      sevenCurveX x p c q i t ≠ 0 := by
    have hh := norm_sub_norm_le x (x - sevenCurveX x p c q i t)
    rw [norm_sub_rev x (sevenCurveX x p c q i t), sub_sub_cancel] at hh
    exact norm_pos_iff.mp (by linarith [hdisp i t ht])
  have hFi (i : Fin 7) := seven_flux_integrable hc i (hXn i)
  have hZi (i : Fin 7) : IntervalIntegrable
      (fun t => positivePieceRoot i (criticalSigma x s) t * positivePieceVelocity i t)
      volume 0 1 :=
    ((seven_reference_continuousOn i hσH).mul
      (seven_velocity_continuous i).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  let M := 120 * sevenRootError ‖x‖ + 4800 * suffixRadius ‖x‖ / ‖x‖ + 960 / ‖x‖ ^ 3
  have hbound (i : Fin 7) :
      ‖∫ t in (0 : ℝ)..1, (x * sevenFlux x s p c q i t +
        2 * (positivePieceRoot i (criticalSigma x s) t * positivePieceVelocity i t))‖ ≤ M := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          exact ⟨ht.1.le, ht.2⟩
        have hA : ‖sevenCurveX x p c q i t - x‖ ≤ ‖x‖ / 2 := by
          linarith [hdisp i t ht']
        have hh := scaled_flux_integrand_bound (x := x)
          (A := sevenCurveX x p c q i t - x) (R := suffixRadius ‖x‖)
          (by linarith) (suffixRadius_nonneg (by linarith))
          (seven_root_error_nonneg (by linarith)) (hdisp i t ht') hA
          (hroot i t ht') (seven_static_root_norm i hσsmall ht') (seven_velocity_norm i t)
        simpa only [add_sub_cancel, sevenFlux] using hh)
    simpa only [sub_zero, abs_one, mul_one, M, sevenFlux] using hh
  have he : x * (sevenCurveS x s p c q 6 1 - s) + 2 * positiveNote9Period (criticalSigma x s) =
      ∑ i : Fin 7, ∫ t in (0 : ℝ)..1,
        (x * sevenFlux x s p c q i t +
          2 * (positivePieceRoot i (criticalSigma x s) t * positivePieceVelocity i t)) := by
    rw [seven_cycle_telescoping hx0 hc, positiveNote9Period, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_add ((hFi i).const_mul x) ((hZi i).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [he]
  calc
    _ ≤ ∑ i : Fin 7, ‖∫ t in (0 : ℝ)..1,
        (x * sevenFlux x s p c q i t +
          2 * (positivePieceRoot i (criticalSigma x s) t * positivePieceVelocity i t))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 7, M := Finset.sum_le_sum (fun i _ => hbound i)
    _ = sevenFluxError ‖x‖ := by simp [sevenFluxError, M]; ring



/-- Any constructed seven-piece choices on the one original matching tuple
have the actual positive leading flux. -/
theorem actual_seven_cycle_leading_flux {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n)) :
    Tendsto (fun n => x n *
      (actualNativeEnergy .upper (sevenCurveX (x n) (p n) (c n) (q n) 6 1) -
        actualNativeEnergy .upper (x n))) atTop (𝓝 (48 / 5)) := by
  obtain ⟨δ, T, hδ, _, hcompare⟩ := exists_seven_flux_comparison
  obtain ⟨hx, _hfallback, _hroot, hw, _hd, hnorm, _he, _hi, h24, _hlw, _h169⟩ := hm
  have hs0 : Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) := by
    simpa only [hx] using actual_energy_zero w hw
  have hσ : ∀ᶠ n : ℕ in atTop,
      4 / ‖x n‖ ≤ ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤ 32 / ‖x n‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤
        2 * (criticalSigma (x n) (actualNativeEnergy .upper (x n))).im := by
    simpa only [hx] using critical_actual_sigma_sector w hw
  have hσzero : Tendsto (fun n => criticalSigma (x n) (actualNativeEnergy .upper (x n)))
      atTop (𝓝 0) := by
    have hi := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnorm).const_mul 32
    have hb : Tendsto (fun n => 32 / ‖x n‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using
        hi.congr (fun n => by simp only [Function.comp_apply, div_eq_mul_inv])
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (hσ.mono (fun _ h => h.2.1)) hb
  have hσsmall : ∀ᶠ n : ℕ in atTop,
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤ 1 / 200 :=
    (hσzero.norm.eventually_lt_const
      (by norm_num : ‖(0 : ℂ)‖ < 1 / 200)).mono (fun _ h => h.le)
  have hσdomain : ∀ᶠ n : ℕ in atTop,
      criticalSigma (x n) (actualNativeEnergy .upper (x n)) ∈ lowerContourDomain := by
    filter_upwards [hσ, hσsmall, hnorm.eventually_gt_atTop 0] with n hn hs hn0
    refine ⟨?_, by linarith⟩
    have hp : 0 < 4 / ‖x n‖ := by positivity
    linarith [hn.1, hn.2.2]
  have hper := nativeLowerContourPeriod_zero_limit_value.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hσzero, hσdomain⟩)
  have hpositive : Tendsto
      (fun n => positiveNote9Period (criticalSigma (x n) (actualNativeEnergy .upper (x n))))
      atTop (𝓝 (-24 / 5 : ℂ)) := by
    apply hper.congr'
    filter_upwards [hσdomain] with n hn
    rw [positiveNote9Period_eq, nativeNote9CWPeriod_eq hn]
    rfl
  have h24event : ∀ᶠ n : ℕ in atTop,
      0 ≤ (actualNativeEnergy .upper (x n)).im ∧ ‖x n * actualNativeEnergy .upper (x n)‖ ≤ 10 := by
    obtain ⟨N, _, hN⟩ := h24 1 (by norm_num)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨(hN n hn).2.2.2.1.le, (hN n hn).2.2.2.2.2.1.le⟩
  have hsδ : ∀ᶠ n : ℕ in atTop, ‖actualNativeEnergy .upper (x n)‖ ≤ δ :=
    (hs0.norm.eventually_lt_const (by simpa using hδ)).mono (fun _ h => h.le)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖x n * (sevenCurveS (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) 6 1 -
        actualNativeEnergy .upper (x n)) +
        2 * positiveNote9Period (criticalSigma (x n) (actualNativeEnergy .upper (x n)))‖ ≤
          sevenFluxError ‖x n‖ := by
    filter_upwards [hcy, h24event, hsδ, hnorm.eventually_ge_atTop T, hσ,
      hσdomain, hσsmall] with n hc h24n hsn hxn hσn hσDn hσsn
    exact hcompare _ _ h24n.1 hsn h24n.2 hxn hσn.1 hσn.2.1 hσn.2.2
      ⟨hσDn.1, by have hh := hσDn.2; linarith⟩ hσsn _ _ _ hc
  have herr : Tendsto (fun n => x n *
      (sevenCurveS (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) 6 1 -
        actualNativeEnergy .upper (x n)) +
        2 * positiveNote9Period (criticalSigma (x n) (actualNativeEnergy .upper (x n))))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound
        (sevenFluxError_tendsto.comp hnorm))
  have hflux := herr.sub (hpositive.const_mul 2)
  norm_num only [mul_div_assoc, mul_neg, mul_one, zero_sub, neg_neg] at hflux
  have hout : Tendsto (fun n => x n *
      (sevenCurveS (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) 6 1 -
        actualNativeEnergy .upper (x n))) atTop (𝓝 (48 / 5 : ℂ)) := by
    convert hflux using 1
    · funext n
      ring
  apply hout.congr'
  filter_upwards [hcy] with n hn
  rw [(seven_cycle_ordinary hn 6 1 (by norm_num)).2.2.2.1]



/-- First hit of the base on this prescribed lifted contour, in its parameter order. -/
lemma positive_base_first_hit (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    positivePieceCoordinate i t = -4 ↔ (i = 0 ∧ t = 0) ∨ (i = 6 ∧ t = 1) := by
  fin_cases i
  · change prefixCoordinate 0 t = -4 ↔ _
    rw [prefixCoordinate_zero]
    constructor
    · intro he
      have hr := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, mul_zero, sub_zero] at hr
      norm_num at hr
      exact Or.inl ⟨rfl, by linarith⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · simp
      · contradiction
  · have hn : ‖positivePieceCoordinate (1 : Fin 7) t‖ = 6 := terminal_arc_norm (1 - t)
    have hh : positivePieceCoordinate (1 : Fin 7) t ≠ -4 := by
      intro he
      rw [he] at hn
      norm_num at hn
    simpa using hh
  · have hp : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hx := (note9Real_mem (5 : Fin 6) hp).1
    have hh : positivePieceCoordinate (2 : Fin 7) t ≠ -4 := by
      intro he
      have hr := congrArg Complex.re he
      change (note9Point 5 1 (1 - t)).re = (-4 : ℂ).re at hr
      simp only [note9Point, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
        sub_zero, add_zero] at hr
      norm_num [note9X] at hx
      norm_num at hr
      linarith
    simpa using hh
  · have hh : positivePieceCoordinate (3 : Fin 7) t ≠ -4 := by
      intro he
      rw [← criticalCoordinate_original] at he
      have hr := congrArg Complex.re he
      norm_num [criticalCoordinate, criticalA] at hr
      linarith [ht.2]
    simpa using hh
  · have hh : positivePieceCoordinate (4 : Fin 7) t ≠ -4 := by
      intro he
      change suffixCoordinate 0 t = -4 at he
      rw [suffixCoordinate_formula] at he
      have hr := congrArg Complex.re he
      norm_num at hr
      linarith [ht.2]
    simpa using hh
  · have hh : positivePieceCoordinate (5 : Fin 7) t ≠ -4 := by
      intro he
      change suffixCoordinate 1 t = -4 at he
      rw [suffixCoordinate_formula] at he
      have hr := congrArg Complex.re he
      norm_num at hr
      linarith [ht.2]
    simpa using hh
  · change suffixCoordinate 2 t = -4 ↔ _
    constructor
    · intro he
      rw [suffixCoordinate_formula] at he
      have hr := congrArg Complex.re he
      norm_num at hr
      exact Or.inr ⟨rfl, by linarith⟩
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
      · contradiction
      · exact suffix_final_coordinate

/-- One genuine nontrivial return on the specified positive lift. It keeps
all original matching fields, and supplies the dynamic +48/5 energy flux. -/
theorem exists_actual_positive_first_return :
    ∃ (w x : ℕ → ℂ) (N₀ : ℕ) (p : ℕ → Fin 3 → PrefixSpace)
      (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace),
      HasOriginalMatchingData w x N₀ ∧
      (∀ᶠ n : ℕ in atTop,
        IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) ∧
        AnalyticAt ℂ (actualNativeSolution .upper) (sevenCurveX (x n) (p n) (c n) (q n) 6 1) ∧
        actualNativeSolution .upper (sevenCurveX (x n) (p n) (c n) (q n) 6 1) = -4 ∧
        sevenCurveX (x n) (p n) (c n) (q n) 6 1 ≠ x n ∧
        ∀ (i : Fin 7) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
          (actualNativeSolution .upper (sevenCurveX (x n) (p n) (c n) (q n) i t) = -4 ↔
            (i = 0 ∧ t = 0) ∨ (i = 6 ∧ t = 1))) ∧
      Tendsto (fun n => x n *
        (actualNativeEnergy .upper (sevenCurveX (x n) (p n) (c n) (q n) 6 1) -
          actualNativeEnergy .upper (x n))) atTop (𝓝 (48 / 5)) := by
  obtain ⟨w, x, N₀, hm, N, _, hcycle⟩ := exists_actual_matched_seven_piece_cycles
  have htot : ∀ n : ℕ, ∃ (p : Fin 3 → PrefixSpace) (c : PrefixSpace)
      (q : Fin 3 → PrefixSpace), N ≤ n →
        IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) p c q := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨p, c, q, hc⟩ := hcycle n hn
      exact ⟨p, c, q, fun _ => hc⟩
    · exact ⟨0, 0, 0, fun h => False.elim (hn h)⟩
  choose p c q hc using htot
  have hcy : ∀ᶠ n : ℕ in atTop,
      IsActualSevenPieceCycle (x n) (actualNativeEnergy .upper (x n)) (p n) (c n) (q n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hc n hn
  have hflux := actual_seven_cycle_leading_flux hm p c q hcy
  have hnonzero : ∀ᶠ n : ℕ in atTop, 0 < ‖x n *
      (actualNativeEnergy .upper (sevenCurveX (x n) (p n) (c n) (q n) 6 1) -
        actualNativeEnergy .upper (x n))‖ :=
    hflux.norm.eventually_const_lt (by norm_num : (0 : ℝ) < ‖(48 / 5 : ℂ)‖)
  refine ⟨w, x, N₀, p, c, q, hm, ?_, hflux⟩
  filter_upwards [hcy, hnonzero] with n hcn hne
  have hret := seven_cycle_ordinary hcn 6 1 (by norm_num)
  refine ⟨hcn, hret.1, hret.2.1.trans suffix_final_coordinate, ?_, ?_⟩
  · intro he
    rw [he, sub_self, mul_zero, norm_zero] at hne
    exact (lt_irrefl (0 : ℝ)) hne
  · intro i t ht
    rw [(seven_cycle_ordinary hcn i t ht).2.1]
    exact positive_base_first_hit i ht

end WP.Analysis.PainlevePositiveSuffix
