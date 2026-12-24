import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactPositiveReturn

/-! Second-order compact return expansions for the same ordinary actual solution. -/
noncomputable section
namespace WP.Analysis.PainleveCompactReturn
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveOriginalContour
open PainleveBorel PainleveNativeEnergy PainleveNativeActual
open scoped Topology

def compactFieldZero (v r : ℂ) : PrefixState := ![v / r, -2 * v * r]
def compactFieldOne (v r : ℂ) (Y : PrefixState) : PrefixState :=
  ![-v * Y 1 / (2 * r ^ 3), v * (2 * r * Y 0 - Y 1 / r)]

def compactRemainderBound (b R : ℝ) : ℝ :=
  90 * R ^ 2 * b ^ 5 + 60 * R ^ 2 * (b ^ 3 + b + 40) + 960

def compactLinearBound (b : ℝ) : ℝ := 15 * b ^ 3 + 1200 + 30 * b

lemma compact_inverse_first_identity {r V e B : ℂ} (hr : r ≠ 0) (hV : V ≠ 0)
    (hsq : V ^ 2 = r ^ 2 + e * B) :
    V⁻¹ - r⁻¹ + e * B / (2 * r ^ 3) =
      (V - r) ^ 2 * (r⁻¹ ^ 2 * V⁻¹ + r⁻¹ ^ 3 / 2) := by
  field_simp [hr, hV]
  linear_combination -V * hsq

lemma compact_root_first_identity {r V e B : ℂ} (hr : r ≠ 0)
    (hsq : V ^ 2 = r ^ 2 + e * B) :
    V - r - e * B / (2 * r) = -(V - r) ^ 2 / (2 * r) := by
  field_simp [hr]
  linear_combination hsq

lemma compact_factor_first_identity {q : ℂ} (hq : 1 + q ≠ 0) :
    (1 + q)⁻¹ - 1 + q = q ^ 2 * (1 + q)⁻¹ := by
  field_simp [hq]
  ring

set_option maxHeartbeats 800000 in
-- The algebra uses the actual square identity; it never chooses a fresh square-root sheet.
lemma compact_scalar_first_bounds {r V e A B : ℂ} {b R : ℝ}
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hr : r ≠ 0) (hV : V ≠ 0)
    (hsq : V ^ 2 = r ^ 2 + e * B) (hir : ‖r⁻¹‖ ≤ b) (hiV : ‖V⁻¹‖ ≤ 2 * b)
    (hrn : ‖r‖ ≤ 20) (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R)
    (hVr : ‖V - r‖ ≤ R * b * ‖e‖) (hq : 1 + e * A ≠ 0)
    (hW : ‖(1 + e * A)⁻¹‖ ≤ 2) :
    ‖V⁻¹ - r⁻¹ + e * B / (2 * r ^ 3)‖ ≤ 3 * R ^ 2 * b ^ 5 * ‖e‖ ^ 2 ∧
    ‖V * (1 + e * A)⁻¹ - r - e * (B / (2 * r) - r * A)‖ ≤
      R ^ 2 * (b ^ 3 + b + 40) * ‖e‖ ^ 2 := by
  have hroot : ‖V - r - e * B / (2 * r)‖ ≤ R ^ 2 * b ^ 3 / 2 * ‖e‖ ^ 2 := by
    rw [compact_root_first_identity hr hsq]
    simp only [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_ofNat,
      div_mul_eq_mul_div]
    calc
      _ = ‖V - r‖ ^ 2 * ‖r⁻¹‖ / 2 := by rw [norm_inv]; ring
      _ ≤ (R * b * ‖e‖) ^ 2 * b / 2 := by gcongr
      _ = _ := by ring
  have hWinv : ‖(1 + e * A)⁻¹ - 1‖ ≤ 2 * R * ‖e‖ := by
    have he : (1 + e * A)⁻¹ - 1 = -(e * A) * (1 + e * A)⁻¹ := by
      field_simp [hq]
      ring
    rw [he, norm_mul, norm_neg, norm_mul]
    calc
      _ ≤ ‖e‖ * R * 2 := by gcongr
      _ = _ := by ring
  have hWrem : ‖(1 + e * A)⁻¹ - 1 + e * A‖ ≤ 2 * R ^ 2 * ‖e‖ ^ 2 := by
    rw [compact_factor_first_identity hq, norm_mul, norm_pow, norm_mul]
    calc
      _ ≤ (‖e‖ * R) ^ 2 * 2 := by gcongr
      _ = _ := by ring
  constructor
  · rw [compact_inverse_first_identity hr hV hsq, norm_mul, norm_pow]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
    simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
    calc
      _ ≤ (R * b * ‖e‖) ^ 2 * (b ^ 2 * (2 * b) + b ^ 3 / 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (R * ‖e‖), pow_nonneg hb 5]
  · have he : V * (1 + e * A)⁻¹ - r - e * (B / (2 * r) - r * A) =
        (V - r - e * B / (2 * r)) * (1 + e * A)⁻¹ +
        (e * B / (2 * r)) * ((1 + e * A)⁻¹ - 1) +
        r * ((1 + e * A)⁻¹ - 1 + e * A) := by ring
    rw [he]
    apply norm_add₃_le.trans
    simp only [norm_mul]
    have hhalf : ‖e * B / (2 * r)‖ ≤ ‖e‖ * R * b / 2 := by
      simp only [norm_div, norm_mul, Complex.norm_ofNat]
      calc
        _ = ‖e‖ * ‖B‖ * ‖r⁻¹‖ / 2 := by rw [norm_inv]; ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ (R ^ 2 * b ^ 3 / 2 * ‖e‖ ^ 2) * 2 +
          (‖e‖ * R * b / 2) * (2 * R * ‖e‖) + 20 * (2 * R ^ 2 * ‖e‖ ^ 2) := by
        gcongr
      _ = _ := by ring

lemma compactFieldOne_sub (v r : ℂ) (Y Z : PrefixState) :
    compactFieldOne v r Y - compactFieldOne v r Z = compactFieldOne v r (Y - Z) := by
  ext i
  fin_cases i <;> simp [compactFieldOne] <;> ring

lemma compactFieldOne_norm {v r : ℂ} {Y : PrefixState} {b : ℝ}
    (hb : 0 ≤ b) (hv : ‖v‖ ≤ 30) (hr : ‖r‖ ≤ 20) (hi : ‖r⁻¹‖ ≤ b) :
    ‖compactFieldOne v r Y‖ ≤ compactLinearBound b * ‖Y‖ := by
  have hY0 : ‖Y 0‖ ≤ ‖Y‖ := norm_le_pi_norm Y 0
  have hY1 : ‖Y 1‖ ≤ ‖Y‖ := norm_le_pi_norm Y 1
  apply (pi_norm_le_iff_of_nonneg (by unfold compactLinearBound; positivity)).mpr
  intro i
  fin_cases i
  · change ‖-v * Y 1 / (2 * r ^ 3)‖ ≤ _
    simp only [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat]
    calc
      _ = ‖v‖ * ‖Y 1‖ * ‖r⁻¹‖ ^ 3 / 2 := by rw [norm_inv]; ring
      _ ≤ 30 * ‖Y‖ * b ^ 3 / 2 := by gcongr
      _ ≤ _ := by
        unfold compactLinearBound
        nlinarith [mul_nonneg hb (norm_nonneg Y), norm_nonneg Y]
  · change ‖v * (2 * r * Y 0 - Y 1 / r)‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg v)).trans
    simp only [norm_mul, norm_div, Complex.norm_ofNat]
    calc
      _ = ‖v‖ * (2 * ‖r‖ * ‖Y 0‖ + ‖Y 1‖ * ‖r⁻¹‖) := by rw [norm_inv]; ring
      _ ≤ 30 * (2 * 20 * ‖Y‖ + ‖Y‖ * b) := by gcongr
      _ ≤ _ := by
        unfold compactLinearBound
        nlinarith [mul_nonneg (pow_nonneg hb 3) (norm_nonneg Y)]

set_option maxHeartbeats 800000 in
-- Uniform algebraic remainder, with the original nonautonomous forcing retained.
lemma compact_pair_first_remainder {v r V e : ℂ} {Y : PrefixState} {b R : ℝ}
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hr : r ≠ 0) (hV : V ≠ 0)
    (hsq : V ^ 2 = r ^ 2 + e * Y 1) (hir : ‖r⁻¹‖ ≤ b) (hiV : ‖V⁻¹‖ ≤ 2 * b)
    (hv : ‖v‖ ≤ 30) (hrn : ‖r‖ ≤ 20) (hY : ‖Y‖ ≤ R) (he : ‖e‖ ≤ 1)
    (hVr : ‖V - r‖ ≤ R * b * ‖e‖) (hq : 1 + e * Y 0 ≠ 0)
    (hW : ‖(1 + e * Y 0)⁻¹‖ ≤ 2) :
    ‖(![v / V, v * (-2 * V * (1 + e * Y 0)⁻¹ +
        (784 / 625 : ℂ) * e ^ 3 * ((1 + e * Y 0)⁻¹) ^ 4)] : PrefixState) -
      compactFieldZero v r - e • compactFieldOne v r Y‖ ≤
        compactRemainderBound b R * ‖e‖ ^ 2 := by
  have hYc (i : Fin 2) : ‖Y i‖ ≤ R := (norm_le_pi_norm Y i).trans hY
  obtain ⟨hInv, hProd⟩ := compact_scalar_first_bounds hb hR hr hV hsq hir hiV hrn
    (hYc 0) (hYc 1) hVr hq hW
  have hForce : ‖(784 / 625 : ℂ) * e ^ 3 * ((1 + e * Y 0)⁻¹) ^ 4‖ ≤ 32 * ‖e‖ ^ 2 := by
    simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
    calc
      _ ≤ (784 / 625 : ℝ) * (‖e‖ ^ 2 * 1) * 2 ^ 4 := by
        rw [pow_succ ‖e‖ 2]
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ‖e‖]
  have hC0 : 0 ≤ 90 * R ^ 2 * b ^ 5 := by positivity
  have hC1 : 0 ≤ 60 * R ^ 2 * (b ^ 3 + b + 40) := by positivity
  apply (pi_norm_le_iff_of_nonneg (by unfold compactRemainderBound; positivity)).mpr
  intro i
  fin_cases i
  · change ‖v / V - v / r - e * (-v * Y 1 / (2 * r ^ 3))‖ ≤ _
    have heq : v / V - v / r - e * (-v * Y 1 / (2 * r ^ 3)) =
        v * (V⁻¹ - r⁻¹ + e * Y 1 / (2 * r ^ 3)) := by ring
    rw [heq, norm_mul]
    calc
      _ ≤ 30 * (3 * R ^ 2 * b ^ 5 * ‖e‖ ^ 2) := by gcongr
      _ ≤ _ := by unfold compactRemainderBound; nlinarith [sq_nonneg ‖e‖]
  · change ‖v * (-2 * V * (1 + e * Y 0)⁻¹ +
        (784 / 625 : ℂ) * e ^ 3 * ((1 + e * Y 0)⁻¹) ^ 4) - (-2 * v * r) -
        e * (v * (2 * r * Y 0 - Y 1 / r))‖ ≤ _
    have heq : v * (-2 * V * (1 + e * Y 0)⁻¹ +
        (784 / 625 : ℂ) * e ^ 3 * ((1 + e * Y 0)⁻¹) ^ 4) - (-2 * v * r) -
        e * (v * (2 * r * Y 0 - Y 1 / r)) =
        v * (-2 * (V * (1 + e * Y 0)⁻¹ - r - e * (Y 1 / (2 * r) - r * Y 0)) +
          (784 / 625 : ℂ) * e ^ 3 * ((1 + e * Y 0)⁻¹) ^ 4) := by ring
    rw [heq, norm_mul]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg v)).trans
    rw [norm_mul, norm_neg, Complex.norm_ofNat]
    calc
      _ ≤ 30 * (2 * (R ^ 2 * (b ^ 3 + b + 40) * ‖e‖ ^ 2) + 32 * ‖e‖ ^ 2) := by
        gcongr
      _ ≤ _ := by unfold compactRemainderBound; nlinarith [sq_nonneg ‖e‖]


lemma compact_partial_norm {F : Fin 7 → ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ‖F i t‖ ≤ C) (i : Fin 7)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖longPiecePartial F i t‖ ≤ 8 * C := by
  have hfull (j : Fin 7) : ‖∫ u : ℝ in (0 : ℝ)..1, F j u‖ ≤ C := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (fun u hu => hF j u (by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        exact ⟨hu.1.le, hu.2⟩))
  have hpart : ‖∫ u : ℝ in (0 : ℝ)..t, F i u‖ ≤ C := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (fun u hu => hF i u (by
        rw [uIoc_of_le ht.1] at hu
        exact ⟨hu.1.le, hu.2.trans ht.2⟩))
    rw [sub_zero, abs_of_nonneg ht.1] at hh
    exact hh.trans (by nlinarith [ht.2])
  unfold longPiecePartial
  apply (norm_add_le _ _).trans
  have hsum : ‖∑ j : Fin 7, if j < i then ∫ u : ℝ in (0 : ℝ)..1, F j u else 0‖ ≤ 7 * C := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : Fin 7, C := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact hfull j
        · simpa using hC
      _ = _ := by simp
  linarith

def compactPartialC (i : Fin 7) (s : ℂ) (t : ℝ) : ℂ :=
  longPiecePartial (fun j u => positivePartialJ j s u * positivePieceVelocity j u /
    positivePieceRoot j s u ^ 3) i t

def compactProfileZero (i : Fin 7) (s : ℂ) (t : ℝ) : PrefixState :=
  ![positivePartialL i s t, -2 * positivePartialJ i s t]
def compactProfileOne (i : Fin 7) (s : ℂ) (t : ℝ) : PrefixState :=
  ![compactPartialC i s t, 2 * positivePartialJ i s t * positivePartialL i s t]

def compactProfileZeroBound (b : ℝ) : ℝ := 10000 + 240 * b
def compactProfileOneBound (b : ℝ) : ℝ := 1152000 * b ^ 3 + 2304000 * b

lemma compact_correction_form_continuous (j : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (fun u => positivePartialJ j s u * positivePieceVelocity j u /
      positivePieceRoot j s u ^ 3) (Icc (0 : ℝ) 1) :=
  (((positivePartialJ_continuousOn j hs).mul (seven_velocity_continuous j).continuousOn).div
    ((seven_reference_continuousOn j hs).pow 3)
    (fun _u hu => pow_ne_zero 3 (positivePieceRoot_ne_zero j hs hu)))

lemma compactProfileZero_continuous (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (compactProfileZero i s) (Icc (0 : ℝ) 1) := by
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · exact positiveLongPartial_continuous true i hs
  · exact continuousOn_const.mul (positivePartialJ_continuousOn i hs)

lemma compactProfileOne_continuous (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (compactProfileOne i s) (Icc (0 : ℝ) 1) := by
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · exact longPiecePartial_continuous (fun j => compact_correction_form_continuous j hs) i
  · exact (continuousOn_const.mul (positivePartialJ_continuousOn i hs)).mul
      (positiveLongPartial_continuous true i hs)

lemma compactProfileZero_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (compactProfileZero i s)
      (compactFieldZero (positivePieceVelocity i t) (positivePieceRoot i s t)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact positiveLongPartial_hasDerivAt true i hs ht
  · change HasDerivAt (fun u => -2 * positivePartialJ i s u)
      (-2 * positivePieceVelocity i t * positivePieceRoot i s t) t
    convert (positivePartialJ_hasDerivAt i hs ht).const_mul (-2) using 1
    ring

lemma compactProfileOne_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (compactProfileOne i s)
      (compactFieldOne (positivePieceVelocity i t) (positivePieceRoot i s t)
        (compactProfileZero i s t)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivAt (compactPartialC i s)
      (-positivePieceVelocity i t * (-2 * positivePartialJ i s t) /
        (2 * positivePieceRoot i s t ^ 3)) t
    have hh := longPiecePartial_hasDerivAt (fun j => compact_correction_form_continuous j hs) i ht
    convert hh using 1
    · rfl
    · ring
  · change HasDerivAt (fun u => 2 * positivePartialJ i s u * positivePartialL i s u)
      (positivePieceVelocity i t * (2 * positivePieceRoot i s t * positivePartialL i s t -
        (-2 * positivePartialJ i s t) / positivePieceRoot i s t)) t
    have hh := ((positivePartialJ_hasDerivAt i hs ht).const_mul 2).mul
      (positiveLongPartial_hasDerivAt true i hs ht)
    convert hh using 1
    · rfl
    · change _ = 2 * (positivePieceRoot i s t * positivePieceVelocity i t) *
        positivePartialL i s t + 2 * positivePartialJ i s t *
          (positivePieceVelocity i t / positivePieceRoot i s t)
      ring

lemma compactProfile_base (s : ℂ) :
    compactProfileZero 0 s 0 = 0 ∧ compactProfileOne 0 s 0 = 0 := by
  simp [compactProfileZero, compactProfileOne, compactPartialC, positivePartialJ,
    positivePartialL, positiveLongPartial, longPiecePartial_base]

lemma compactProfile_join (i : Fin 6) (s : ℂ) :
    compactProfileZero i.castSucc s 1 = compactProfileZero i.succ s 0 ∧
    compactProfileOne i.castSucc s 1 = compactProfileOne i.succ s 0 := by
  have hL : positivePartialL i.castSucc s 1 = positivePartialL i.succ s 0 :=
    longPiecePartial_join _ i
  have hC : compactPartialC i.castSucc s 1 = compactPartialC i.succ s 0 :=
    longPiecePartial_join _ i
  simp only [compactProfileZero, compactProfileOne, positivePartialJ_join, hL, hC, and_self]

lemma compactProfile_end (s : ℂ) :
    compactProfileZero 6 s 1 = ![positiveNote9ReciprocalPeriod s, -2 * positiveNote9Period s] ∧
    compactProfileOne 6 s 1 =
      ![positiveTimeCorrection s, 2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s] := by
  have hL : positivePartialL 6 s 1 = positiveNote9ReciprocalPeriod s := by
    simpa only [positivePartialL, Bool.true_eq, ite_true, positiveNote9ReciprocalPeriod_eq] using
      positiveLongPartial_end true s
  have hC : compactPartialC 6 s 1 = positiveTimeCorrection s := longPiecePartial_end _
  simp only [compactProfileZero, compactProfileOne, positivePartialJ_end, hL, hC, and_self]

set_option maxHeartbeats 800000 in
-- Bounds include all seven cumulative static integrals.
lemma compactProfile_bounds {s : ℂ} {b : ℝ} (hb : 0 ≤ b) (hs : ‖s‖ ≤ 5)
    (hi : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ‖(positivePieceRoot i s t)⁻¹‖ ≤ b)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖compactProfileZero i s t‖ ≤ compactProfileZeroBound b ∧
    ‖compactProfileOne i s t‖ ≤ compactProfileOneBound b := by
  have hJ (j : Fin 7) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖positivePartialJ j s u‖ ≤ 4800 := by
    apply (compact_partial_norm (by norm_num : (0 : ℝ) ≤ 600) ?_ j hu).trans (by norm_num)
    intro k v hv
    change ‖positivePieceRoot k s v * positivePieceVelocity k v‖ ≤ 600
    rw [norm_mul]
    exact (mul_le_mul (positiveRoot_norm hs k hv) (seven_velocity_norm k v)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hL (j : Fin 7) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖positivePartialL j s u‖ ≤ 240 * b := by
    apply (compact_partial_norm (by positivity : 0 ≤ 30 * b) ?_ j hu).trans (by ring_nf; rfl)
    intro k v hv
    change ‖positivePieceVelocity k v / positivePieceRoot k s v‖ ≤ 30 * b
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (seven_velocity_norm k v) (hi k v hv) (norm_nonneg _) (by norm_num)
  have hC : ‖compactPartialC i s t‖ ≤ 1152000 * b ^ 3 := by
    apply (compact_partial_norm (by positivity : 0 ≤ 144000 * b ^ 3) ?_ i ht).trans
      (by ring_nf; rfl)
    intro j u hu
    rw [div_eq_mul_inv, norm_mul, norm_mul, ← inv_pow, norm_pow]
    calc
      _ ≤ 4800 * 30 * b ^ 3 := by
        gcongr
        · exact hJ j u hu
        · exact seven_velocity_norm j u
        · exact hi j u hu
      _ = _ := by ring
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by unfold compactProfileZeroBound; positivity)).mpr
    intro j
    fin_cases j
    · exact (hL i t ht).trans (by unfold compactProfileZeroBound; linarith)
    · change ‖-2 * positivePartialJ i s t‖ ≤ _
      rw [norm_mul]
      norm_num only [norm_neg, Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (hJ i t ht) (by norm_num)).trans
        (by unfold compactProfileZeroBound; linarith)
  · apply (pi_norm_le_iff_of_nonneg (by unfold compactProfileOneBound; positivity)).mpr
    intro j
    fin_cases j
    · exact hC.trans (by unfold compactProfileOneBound; linarith)
    · change ‖2 * positivePartialJ i s t * positivePartialL i s t‖ ≤ _
      simp only [norm_mul, Complex.norm_ofNat]
      calc
        _ ≤ 2 * 4800 * (240 * b) := by
          gcongr
          · exact hJ i t ht
          · exact hL i t ht
        _ ≤ _ := by unfold compactProfileOneBound; nlinarith [pow_nonneg hb 3]


set_option maxHeartbeats 800000 in
-- Instantiate the algebraic remainder with the actual anchored root.
lemma compact_normalized_first_remainder {a R : ℝ} {v r x : ℂ} {Y : PrefixState}
    (ha : 0 < a) (hR : 0 ≤ R) (hrl : a ≤ ‖r‖) (hru : ‖r‖ ≤ 20) (hv : ‖v‖ ≤ 30)
    (hx : 1 ≤ ‖x‖) (hY : ‖Y‖ ≤ R) (hρ : 2 * R ≤ ‖x‖)
    (hV : a / 2 ≤ ‖prefixAnchoredRoot r x (Y 1)‖) :
    ‖prefixNormalizedField v r x Y - compactFieldZero v r - x⁻¹ • compactFieldOne v r Y‖ ≤
      compactRemainderBound (1 / a) R * ‖x⁻¹‖ ^ 2 := by
  have hr : r ≠ 0 := norm_pos_iff.mp (ha.trans_le hrl)
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hVn : prefixAnchoredRoot r x (Y 1) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hV)
  have hi : ‖r⁻¹‖ ≤ 1 / a := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le ha hrl
  have hiV : ‖(prefixAnchoredRoot r x (Y 1))⁻¹‖ ≤ 2 * (1 / a) := by
    rw [norm_inv, ← one_div]
    exact (one_div_le_one_div_of_le (by positivity : 0 < a / 2) hV).trans_eq (by ring)
  have hY0 : ‖Y 0‖ ≤ R := (norm_le_pi_norm Y 0).trans hY
  have hY1 : ‖Y 1‖ ≤ R := (norm_le_pi_norm Y 1).trans hY
  have hVr : ‖prefixAnchoredRoot r x (Y 1) - r‖ ≤ R * (1 / a) * ‖x⁻¹‖ := by
    apply (anchored_root_difference_reference hr hx0 (Y 1)).trans
    calc
      _ ≤ R / (‖x‖ * a) := by gcongr
      _ = _ := by rw [norm_inv]; ring
  obtain ⟨hDen, hW⟩ := prefix_normalized_inverse_norm hxp hY0 hρ
  have hqeq : x⁻¹ * Y 0 = Y 0 / x := by ring
  have hq : 1 + x⁻¹ * Y 0 ≠ 0 := by
    rw [hqeq]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hDen)
  have hW' : ‖(1 + x⁻¹ * Y 0)⁻¹‖ ≤ 2 := by rwa [hqeq]
  have hsq : prefixAnchoredRoot r x (Y 1) ^ 2 = r ^ 2 + x⁻¹ * Y 1 := by
    rw [prefixAnchoredRoot_square hr hx0]
    ring
  have he : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hx
  have hh := compact_pair_first_remainder (by positivity : 0 ≤ 1 / a) hR hr hVn hsq hi hiV
    hv hru hY he hVr hq hW'
  simpa only [hqeq, prefixNormalizedField] using hh

lemma compact_picard_residual {R E : ℝ}
    (F : PrefixTime × PrefixStateBall R → PrefixState) (hF : Continuous F)
    (hLip : ∀ t a b, ‖F (t, a) - F (t, b)‖ ≤
      (1 / 2 : ℝ) * ‖(a : PrefixState) - (b : PrefixState)‖)
    (b : PrefixState) (f g : PrefixSpace) (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R)
    (hfix : f = prefixPicardImage F hF b f hf) (hE : 0 ≤ E)
    (D : ℝ → PrefixState) (hD : ContinuousOn D (Icc (0 : ℝ) 1))
    (hgI : ∀ t : PrefixTime, g t = g ⟨0, by norm_num⟩ + ∫ u : ℝ in (0 : ℝ)..(t : ℝ), D u)
    (hres : ∀ u ∈ Icc (0 : ℝ) 1, ‖prefixRestrictedField F g hg u - D u‖ ≤ E) :
    ‖f - g‖ ≤ 2 * (‖b - g ⟨0, by norm_num⟩‖ + E) := by
  have hIm : ‖prefixPicardImage F hF b g hg - g‖ ≤ ‖b - g ⟨0, by norm_num⟩‖ + E := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    change ‖(b + ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F g hg u) - g t‖ ≤ _
    rw [hgI t]
    have hDi : IntervalIntegrable D volume 0 1 :=
      hD.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
    have hDt : IntervalIntegrable D volume 0 t := hDi.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le t.property.1]
      exact Icc_subset_Icc le_rfl t.property.2)
    rw [show (b + ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F g hg u) -
        (g ⟨0, by norm_num⟩ + ∫ u : ℝ in (0 : ℝ)..(t : ℝ), D u) =
        (b - g ⟨0, by norm_num⟩) +
          ((∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F g hg u) -
            ∫ u : ℝ in (0 : ℝ)..(t : ℝ), D u) by abel]
    rw [← intervalIntegral.integral_sub
      ((prefixRestrictedField_continuous F hF g hg).intervalIntegrable 0 t) hDt]
    apply (norm_add_le _ _).trans
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (t : ℝ)) (fun u hu => hres u (by
        rw [uIoc_of_le t.property.1] at hu
        exact ⟨hu.1.le, hu.2.trans t.property.2⟩))
    rw [sub_zero, abs_of_nonneg t.property.1] at hi
    have hlast := hi.trans (show E * (t : ℝ) ≤ E by nlinarith [t.property.2])
    linarith
  have hC := prefixPicardImage_sub_norm F hF hLip b f g hf hg
  have htriangle : ‖f - g‖ ≤
      ‖prefixPicardImage F hF b f hf - prefixPicardImage F hF b g hg‖ +
        ‖prefixPicardImage F hF b g hg - g‖ := by
    calc
      _ = ‖(prefixPicardImage F hF b f hf - prefixPicardImage F hF b g hg) +
          (prefixPicardImage F hF b g hg - g)‖ := by
        conv_lhs => rw [hfix]
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
  linarith

def compactApproximateState (i : Fin 7) (s x : ℂ) (t : ℝ) : PrefixState :=
  compactProfileZero i s t + x⁻¹ • compactProfileOne i s t

def compactApproximateDerivative (i : Fin 7) (s x : ℂ) (t : ℝ) : PrefixState :=
  compactFieldZero (positivePieceVelocity i t) (positivePieceRoot i s t) +
    x⁻¹ • compactFieldOne (positivePieceVelocity i t) (positivePieceRoot i s t)
      (compactProfileZero i s t)

lemma compactApproximate_continuous (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) (x : ℂ) :
    ContinuousOn (compactApproximateState i s x) (Icc (0 : ℝ) 1) :=
  (compactProfileZero_continuous i hs).add ((compactProfileOne_continuous i hs).const_smul x⁻¹)

set_option maxHeartbeats 800000 in
-- Componentwise continuity uses the nonvanishing original reference root.
lemma compactApproximateDerivative_continuous (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) (x : ℂ) :
    ContinuousOn (compactApproximateDerivative i s x) (Icc (0 : ℝ) 1) := by
  have hv : ContinuousOn (positivePieceVelocity i) (Icc (0 : ℝ) 1) :=
    (seven_velocity_continuous i).continuousOn
  have hr := seven_reference_continuousOn i hs
  have hi : ContinuousOn (fun t => (positivePieceRoot i s t)⁻¹) (Icc (0 : ℝ) 1) :=
    hr.inv₀ (fun t ht => positivePieceRoot_ne_zero i hs ht)
  have hp := compactProfileZero_continuous i hs
  have hp0 := continuousOn_pi.mp hp (0 : Fin 2)
  have hp1 := continuousOn_pi.mp hp (1 : Fin 2)
  have h0 : ContinuousOn (fun t => compactFieldZero (positivePieceVelocity i t)
      (positivePieceRoot i s t)) (Icc (0 : ℝ) 1) := by
    apply continuousOn_pi.mpr
    intro j
    fin_cases j
    · exact hv.mul hi
    · exact (continuousOn_const.mul hv).mul hr
  have h1 : ContinuousOn (fun t => compactFieldOne (positivePieceVelocity i t)
      (positivePieceRoot i s t) (compactProfileZero i s t)) (Icc (0 : ℝ) 1) := by
    apply continuousOn_pi.mpr
    intro j
    fin_cases j
    · convert ((hv.neg.mul hp1).mul (hi.pow 3)).div_const 2 using 1
      funext t
      change -positivePieceVelocity i t * compactProfileZero i s t 1 /
        (2 * positivePieceRoot i s t ^ 3) = _
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply]
      ring
    · exact hv.mul (((continuousOn_const.mul hr).mul hp0).sub
        (hp1.mul hi))
  exact h0.add (h1.const_smul x⁻¹)

lemma compactApproximate_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) (x : ℂ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (compactApproximateState i s x) (compactApproximateDerivative i s x t) t :=
  (compactProfileZero_hasDerivAt i hs ht).add
    ((compactProfileOne_hasDerivAt i hs ht).const_smul x⁻¹)

noncomputable def compactApproximateCurve (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) (x : ℂ) : PrefixSpace :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => compactApproximateState i s x t,
    (compactApproximate_continuous i hs x).comp_continuous continuous_subtype_val
      (fun t => t.property)⟩

lemma compactApproximate_integral (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) (x : ℂ)
    (t : PrefixTime) : compactApproximateCurve i hs x t =
      compactApproximateCurve i hs x ⟨0, by norm_num⟩ +
        ∫ u : ℝ in (0 : ℝ)..(t : ℝ), compactApproximateDerivative i s x u := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    ((compactApproximate_continuous i hs x).mono (Icc_subset_Icc le_rfl t.property.2))
    (fun u hu => compactApproximate_hasDerivAt i hs x ⟨hu.1, hu.2.trans_le t.property.2⟩)
    (((compactApproximateDerivative_continuous i hs x).intervalIntegrable_of_Icc
      (by norm_num : (0 : ℝ) ≤ 1)).mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le t.property.1]
        exact Icc_subset_Icc le_rfl t.property.2))
  change compactApproximateState i s x t = compactApproximateState i s x 0 + _
  rw [hh]
  abel


lemma compactApproximate_bounds {s : ℂ} {b : ℝ} (hb : 0 ≤ b) (hs : ‖s‖ ≤ 5)
    (hi : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ‖(positivePieceRoot i s t)⁻¹‖ ≤ b)
    (i : Fin 7) {x : ℂ} (hx : 1 ≤ ‖x‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖compactApproximateState i s x t‖ ≤ compactProfileZeroBound b + compactProfileOneBound b ∧
    ‖compactApproximateState i s x t - compactProfileZero i s t‖ ≤
      compactProfileOneBound b * ‖x⁻¹‖ := by
  obtain ⟨h0, h1⟩ := compactProfile_bounds hb hs hi i ht
  have he : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx
  have hOne : 0 ≤ compactProfileOneBound b := by unfold compactProfileOneBound; positivity
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact add_le_add h0 ((mul_le_mul he h1 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  · simp only [compactApproximateState, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 800000 in
-- The explicit profile, rather than a desired tracking premise, supplies the residual.
lemma compactApproximate_residual {a R : ℝ} {s x : ℂ}
    (ha : 0 < a) (hR : 0 ≤ R) (hs : ‖s‖ ≤ 5)
    (hi : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ‖(positivePieceRoot i s t)⁻¹‖ ≤ 1 / a)
    (hl : ∀ i t, t ∈ Icc (0 : ℝ) 1 → a ≤ ‖positivePieceRoot i s t‖)
    (hx : 1 ≤ ‖x‖) (hρ : 2 * R ≤ ‖x‖) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : ‖compactApproximateState i s x t‖ ≤ R)
    (hV : a / 2 ≤ ‖prefixAnchoredRoot (positivePieceRoot i s t) x
      (compactApproximateState i s x t 1)‖) :
    ‖prefixNormalizedField (positivePieceVelocity i t) (positivePieceRoot i s t) x
        (compactApproximateState i s x t) - compactApproximateDerivative i s x t‖ ≤
      (compactRemainderBound (1 / a) R +
        compactLinearBound (1 / a) * compactProfileOneBound (1 / a)) * ‖x⁻¹‖ ^ 2 := by
  have hh := compact_normalized_first_remainder ha hR (hl i t ht) (positiveRoot_norm hs i ht)
    (seven_velocity_norm i t) hx hg hρ hV
  have hgd := (compactApproximate_bounds (by positivity : 0 ≤ 1 / a) hs hi i hx ht).2
  have hLin := compactFieldOne_norm (by positivity : 0 ≤ 1 / a)
    (seven_velocity_norm i t) (positiveRoot_norm hs i ht) (hi i t ht)
    (Y := compactApproximateState i s x t - compactProfileZero i s t)
  have hLin0 : 0 ≤ compactLinearBound (1 / a) := by unfold compactLinearBound; positivity
  have heq : prefixNormalizedField (positivePieceVelocity i t) (positivePieceRoot i s t) x
        (compactApproximateState i s x t) - compactApproximateDerivative i s x t =
      (prefixNormalizedField (positivePieceVelocity i t) (positivePieceRoot i s t) x
          (compactApproximateState i s x t) -
        compactFieldZero (positivePieceVelocity i t) (positivePieceRoot i s t) -
        x⁻¹ • compactFieldOne (positivePieceVelocity i t) (positivePieceRoot i s t)
          (compactApproximateState i s x t)) +
      x⁻¹ • (compactFieldOne (positivePieceVelocity i t) (positivePieceRoot i s t)
          (compactApproximateState i s x t) -
        compactFieldOne (positivePieceVelocity i t) (positivePieceRoot i s t)
          (compactProfileZero i s t)) := by
    unfold compactApproximateDerivative
    module
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, compactFieldOne_sub]
  calc
    _ ≤ compactRemainderBound (1 / a) R * ‖x⁻¹‖ ^ 2 +
        ‖x⁻¹‖ * (compactLinearBound (1 / a) *
          (compactProfileOneBound (1 / a) * ‖x⁻¹‖)) := by
      gcongr
      exact hLin.trans (mul_le_mul_of_nonneg_left hgd hLin0)
    _ = _ := by ring

lemma compact_seven_error_bound {E : ℝ} (hE : 0 ≤ E) (e : Fin 7 → ℝ)
    (h0 : e 0 ≤ 2 * E) (hj : ∀ i : Fin 6, e i.succ ≤ 2 * (e i.castSucc + E)) :
    ∀ i, e i ≤ 254 * E := by
  have j0 : e 1 ≤ 2 * (e 0 + E) := hj 0
  have j1 : e 2 ≤ 2 * (e 1 + E) := hj 1
  have j2 : e 3 ≤ 2 * (e 2 + E) := hj 2
  have j3 : e 4 ≤ 2 * (e 3 + E) := hj 3
  have j4 : e 5 ≤ 2 * (e 4 + E) := hj 4
  have j5 : e 6 ≤ 2 * (e 5 + E) := hj 5
  have h1 : e 1 ≤ 6 * E := by linarith [j0]
  have h2 : e 2 ≤ 14 * E := by linarith [j1]
  have h3 : e 3 ≤ 30 * E := by linarith [j2]
  have h4 : e 4 ≤ 62 * E := by linarith [j3]
  have h5 : e 5 ≤ 126 * E := by linarith [j4]
  have h6 : e 6 ≤ 254 * E := by linarith [j5]
  intro i
  fin_cases i
  · change e (0 : Fin 7) ≤ _
    linarith
  · change e (1 : Fin 7) ≤ _
    linarith
  · change e (2 : Fin 7) ≤ _
    linarith
  · change e (3 : Fin 7) ≤ _
    linarith
  · change e (4 : Fin 7) ≤ _
    linarith
  · change e (5 : Fin 7) ≤ _
    linarith
  · change e (6 : Fin 7) ≤ _
    linarith


set_option maxHeartbeats 1600000 in
-- The same seven actual pieces are compared with the explicit approximate Picard curve.
theorem exists_actual_compact_second_order_cycles (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ a M R T C : ℝ,
    0 < a ∧ 0 < M ∧ R = 8 * M ∧ 0 < T ∧ 0 < C ∧
    ∀ s x : ℂ, s ∈ K → T ≤ ‖x‖ → x.im < -(R + 1) →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = positivePieceRoot 0 s 0 →
      ∃ f : Fin 7 → PrefixSpace, IsActualCompactCycle a M s x f ∧
        ∀ (i : Fin 7) t, t ∈ Icc (0 : ℝ) 1 →
          ‖prefixCurveState (f i) t - compactApproximateState i s x t‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨a₀, M, R₀, T₀, ha₀, _, hM, hR₀, hT₀, hcycle⟩ := exists_actual_compact_cycle K hK hsub
  obtain ⟨a, ha, ha1, hgap⟩ := exists_compact_root_gap K hK
    (hsub.trans compactReturnDomain_subset)
  obtain ⟨η₀, hη₀, hfactor⟩ := exists_prefix_factor_disk
  let η := min η₀ (1 / 4 : ℝ)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  let R := 7 * M + compactProfileZeroBound (1 / a) + compactProfileOneBound (1 / a) + 1
  have hP0 : 0 ≤ compactProfileZeroBound (1 / a) := by unfold compactProfileZeroBound; positivity
  have hP1 : 0 ≤ compactProfileOneBound (1 / a) := by unfold compactProfileOneBound; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let Q := max (R / (η * a ^ 2) + 1) (max (2 * R + 2) (2 * compactFieldLip a))
  let T := max T₀ Q
  let E := compactRemainderBound (1 / a) R +
    compactLinearBound (1 / a) * compactProfileOneBound (1 / a)
  have hE : 0 < E := by
    dsimp [E, compactRemainderBound, compactLinearBound, compactProfileOneBound]
    positivity
  refine ⟨a₀, M, R₀, T, 254 * E, ha₀, hM, hR₀, hT₀.trans_le (le_max_left _ _),
    by positivity, ?_⟩
  intro s x hs hx him ha0 hh0 hv0
  have hxt : T₀ ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hq : Q ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hxQ : R / (η * a ^ 2) + 1 ≤ ‖x‖ := (le_max_left _ _).trans hq
  have hxb : 2 * R + 2 ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  have hxL : 2 * compactFieldLip a ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hq)
  have hx1 : 1 ≤ ‖x‖ := by linarith
  have hsH := compactReturnDomain_subset (hsub hs)
  have hs5 := (hsub hs).2.le
  have hi (i : Fin 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(positivePieceRoot i s t)⁻¹‖ ≤ 1 / a := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le ha (hgap s hs i t ht)
  obtain ⟨f, hf⟩ := hcycle s x hs hxt him ha0 hh0 hv0
  let g : Fin 7 → PrefixSpace := fun i => compactApproximateCurve i hsH x
  have hfR (i : Fin 7) : ‖f i‖ ≤ R := (hf.2.2 i).1.trans (by dsimp [R]; linarith)
  have hgR (i : Fin 7) : ‖g i‖ ≤ R := by
    apply (BoundedContinuousFunction.norm_le hR).mpr
    intro t
    exact (compactApproximate_bounds (by positivity : 0 ≤ 1 / a) hs5 hi i hx1 t.property).1.trans
      (by dsimp [R]; linarith)
  have hstep (i : Fin 7) : ‖f i - g i‖ ≤
      2 * (‖f i ⟨0, by norm_num⟩ - g i ⟨0, by norm_num⟩‖ + E * ‖x⁻¹‖ ^ 2) := by
    obtain ⟨hF, _, hLip, hTube⟩ := compact_uniform_field ha ha1 hη hR (min_le_left _ _)
      (min_le_right _ _) hfactor i hsH (fun t ht => hgap s hs i t ht)
      (fun t ht => positiveRoot_norm hs5 i ht) hxQ hx1 (by linarith) hxL
    have hfix : f i = prefixPicardImage (compactBallField R i s x) hF
        (f i ⟨0, by norm_num⟩) (f i) (hfR i) := by
      apply BoundedContinuousFunction.ext
      intro t
      exact (hf.2.2 i).2.2.2.1 t
    apply compact_picard_residual (compactBallField R i s x) hF hLip
      (f i ⟨0, by norm_num⟩) (f i) (g i) (hfR i) (hgR i) hfix
      (by positivity) (compactApproximateDerivative i s x)
      (compactApproximateDerivative_continuous i hsH x) (compactApproximate_integral i hsH x)
    intro u hu
    have hgu : ‖compactApproximateState i s x u‖ ≤ R := by
      exact ((g i).norm_coe_le_norm ⟨u, hu⟩).trans (hgR i)
    let b : PrefixStateBall R := ⟨compactApproximateState i s x u, by
      simpa only [mem_closedBall, dist_zero_right] using hgu⟩
    have hVl := (hTube ⟨u, hu⟩ b).1
    have hh := compactApproximate_residual ha hR hs5 hi (fun i t ht => hgap s hs i t ht)
      hx1 (by linarith) i hu hgu hVl
    simpa only [prefixRestrictedField, compactBallField, prefixStateLift, g,
      compactApproximateCurve, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk, prefixProjection, projIcc_of_mem zero_le_one hu] using hh
  have hb : ‖f 0 ⟨0, by norm_num⟩ - g 0 ⟨0, by norm_num⟩‖ = 0 := by
    rw [hf.1]
    change ‖0 - (compactProfileZero 0 s 0 + x⁻¹ • compactProfileOne 0 s 0)‖ = 0
    rw [(compactProfile_base s).1, (compactProfile_base s).2]
    simp
  have hj (i : Fin 6) :
      ‖f i.succ ⟨0, by norm_num⟩ - g i.succ ⟨0, by norm_num⟩‖ ≤ ‖f i.castSucc - g i.castSucc‖ := by
    rw [hf.2.1 i]
    change ‖f i.castSucc ⟨1, by norm_num⟩ -
      (compactProfileZero i.succ s 0 + x⁻¹ • compactProfileOne i.succ s 0)‖ ≤ _
    rw [← (compactProfile_join i s).1, ← (compactProfile_join i s).2]
    exact (f i.castSucc - g i.castSucc).norm_coe_le_norm ⟨1, by norm_num⟩
  have h0 : ‖f 0 - g 0‖ ≤ 2 * (E * ‖x⁻¹‖ ^ 2) := by simpa only [hb, zero_add] using hstep 0
  have hsucc (i : Fin 6) : ‖f i.succ - g i.succ‖ ≤
      2 * (‖f i.castSucc - g i.castSucc‖ + E * ‖x⁻¹‖ ^ 2) := by linarith [hstep i.succ, hj i]
  have hall := compact_seven_error_bound (by positivity : 0 ≤ E * ‖x⁻¹‖ ^ 2)
    (fun i => ‖f i - g i‖) h0 hsucc
  refine ⟨f, hf, ?_⟩
  intro i t ht
  have hh := ((f i - g i).norm_coe_le_norm ⟨t, ht⟩).trans (hall i)
  change ‖f i ⟨t, ht⟩ - compactApproximateState i s x t‖ ≤ _ at hh
  rw [prefixCurveState_at _ ht]
  apply hh.trans_eq
  rw [norm_inv]
  ring


lemma compact_cycle_endpoint_expansion {a M C : ℝ} {s x : ℂ} {f : Fin 7 → PrefixSpace}
    (hx : x ≠ 0) (hf : IsActualCompactCycle a M s x f)
    (he : ‖prefixCurveState (f 6) 1 - compactApproximateState 6 s x 1‖ ≤ C / ‖x‖ ^ 2) :
    ‖prefixCurveX x (f 6) 1 - x - positiveNote9ReciprocalPeriod s -
        positiveTimeCorrection s / x‖ ≤ C / ‖x‖ ^ 2 ∧
    ‖actualNativeEnergy .upper (prefixCurveX x (f 6) 1) - s + 2 * positiveNote9Period s / x -
        2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s / x ^ 2‖ ≤ C / ‖x‖ ^ 3 := by
  rw [compactApproximateState, (compactProfile_end s).1, (compactProfile_end s).2] at he
  have h0 := (norm_le_pi_norm (prefixCurveState (f 6) 1 -
    (![positiveNote9ReciprocalPeriod s, -2 * positiveNote9Period s] +
      x⁻¹ • ![positiveTimeCorrection s,
        2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s])) (0 : Fin 2)).trans he
  have h1 := (norm_le_pi_norm (prefixCurveState (f 6) 1 -
    (![positiveNote9ReciprocalPeriod s, -2 * positiveNote9Period s] +
      x⁻¹ • ![positiveTimeCorrection s,
        2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s])) (1 : Fin 2)).trans he
  change ‖prefixCurveState (f 6) 1 0 -
    (positiveNote9ReciprocalPeriod s + x⁻¹ * positiveTimeCorrection s)‖ ≤ _ at h0
  change ‖prefixCurveState (f 6) 1 1 -
    (-2 * positiveNote9Period s + x⁻¹ *
      (2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s))‖ ≤ _ at h1
  constructor
  · convert h0 using 1
    congr 1
    unfold prefixCurveX
    ring
  · rw [(compact_cycle_endpoint hf).2.2]
    have hid : prefixCurveS s x (f 6) 1 - s + 2 * positiveNote9Period s / x -
        2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s / x ^ 2 =
      (prefixCurveState (f 6) 1 1 - (-2 * positiveNote9Period s +
        x⁻¹ * (2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s))) / x := by
      unfold prefixCurveS
      ring
    rw [hid, norm_div]
    apply (div_le_div_of_nonneg_right h1 (norm_nonneg x)).trans_eq
    field_simp [norm_ne_zero_iff.mpr hx]

lemma compactPeriodJet_norm_le_end (s : ℂ) :
    ‖positivePeriodJet s‖ ≤ ‖compactProfileZero 6 s 1‖ := by
  rw [(compactProfile_end s).1]
  let P : PrefixState := ![positiveNote9ReciprocalPeriod s, -2 * positiveNote9Period s]
  have h0 : ‖positiveNote9ReciprocalPeriod s‖ ≤ ‖P‖ := norm_le_pi_norm P 0
  have h1 : 2 * ‖positiveNote9Period s‖ ≤ ‖P‖ := by
    simpa only [P, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
      Complex.norm_ofNat] using norm_le_pi_norm P (1 : Fin 2)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg P)).mpr
  intro i
  fin_cases i
  · change ‖positiveNote9Period s‖ ≤ ‖P‖
    linarith [norm_nonneg (positiveNote9Period s)]
  · change ‖positiveNote9ReciprocalPeriod s / 2‖ ≤ ‖P‖
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_nonneg (positiveNote9ReciprocalPeriod s)]


lemma compact_complex_taylor_two {f f₁ f₂ f₃ : ℂ → ℂ} {s y : ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (h₀ : ∀ z ∈ closedBall s ‖y - s‖, HasDerivAt f (f₁ z) z)
    (h₁ : ∀ z ∈ closedBall s ‖y - s‖, HasDerivAt f₁ (f₂ z) z)
    (h₂ : ∀ z ∈ closedBall s ‖y - s‖, HasDerivAt f₂ (f₃ z) z)
    (hB : ∀ z ∈ closedBall s ‖y - s‖, ‖f₃ z‖ ≤ C) :
    ‖f y - f s - (y - s) * f₁ s - (y - s) ^ 2 * f₂ s / 2‖ ≤ C * ‖y - s‖ ^ 3 := by
  let D := ‖y - s‖
  have hs : s ∈ closedBall s D := mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ closedBall s D := by simp only [mem_closedBall, dist_eq_norm, D, le_refl]
  have hn (z : ℂ) (hz : z ∈ closedBall s D) : ‖z - s‖ ≤ D := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  have hdiff₂ (z : ℂ) (hz : z ∈ closedBall s D) : ‖f₂ z - f₂ s‖ ≤ C * D := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (h₂ z hz).hasDerivWithinAt) hB (convex_closedBall s D) hs hz
    exact hh.trans (mul_le_mul_of_nonneg_left (hn z hz) hC)
  let g₁ : ℂ → ℂ := fun z => f₁ z - f₁ s - (z - s) * f₂ s
  have hg₁ (z : ℂ) (hz : z ∈ closedBall s D) :
      HasDerivAt g₁ (f₂ z - f₂ s) z := by
    convert ((h₁ z hz).sub_const (f₁ s)).sub
      (((hasDerivAt_id z).sub_const s).mul_const (f₂ s)) using 1
    · rfl
    · ring
  have hdiff₁ (z : ℂ) (hz : z ∈ closedBall s D) : ‖g₁ z‖ ≤ C * D ^ 2 := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hg₁ z hz).hasDerivWithinAt) hdiff₂ (convex_closedBall s D) hs hz
    have hg₁s : g₁ s = 0 := by simp [g₁]
    rw [hg₁s, sub_zero] at hh
    exact hh.trans (by
      calc
        _ ≤ (C * D) * D := mul_le_mul_of_nonneg_left (hn z hz) (by positivity)
        _ = _ := by ring)
  let g₀ : ℂ → ℂ := fun z => f z - f s - (z - s) * f₁ s - (z - s) ^ 2 * f₂ s / 2
  have hg₀ (z : ℂ) (hz : z ∈ closedBall s D) : HasDerivAt g₀ (g₁ z) z := by
    have hd := (hasDerivAt_id z).sub_const s
    convert ((((h₀ z hz).sub_const (f s)).sub (hd.mul_const (f₁ s))).sub
      (((hd.pow 2).mul_const (f₂ s)).div_const 2)) using 1
    · rfl
    · dsimp [g₁]
      norm_num
      ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hg₀ z hz).hasDerivWithinAt) hdiff₁ (convex_closedBall s D) hs hy
  have hg₀s : g₀ s = 0 := by simp [g₀]
  rw [hg₀s, sub_zero] at hh
  exact hh.trans_eq (by dsimp [D]; ring)

lemma positivePeriod_analytic : AnalyticOnNhd ℂ positiveNote9Period note9FullDomain := by
  rw [funext positiveNote9Period_eq]
  exact nativeNote9CWPeriod_analytic_full

lemma positiveBasePF_analytic : AnalyticOnNhd ℂ positiveBasePF note9FullDomain := by
  have hdiff : DifferentiableOn ℂ positiveBasePF note9FullDomain := by
    intro s hs
    obtain ⟨hs0, hs4⟩ := fullDomain_bad_parameters hs
    have hs4a : 3 * s + 4 ≠ 0 := by
      intro he
      apply hs4
      linear_combination he / 3
    have hden : 3 * s * (3 * s + 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hs0) hs4a
    have hR : DifferentiableAt ℂ (fun z => Complex.sqrt (z - 16 / 3)) s :=
      (Complex.differentiableAt_sqrt (Or.inr (by simpa using hs.1.ne'))).comp s
        (differentiableAt_id.sub_const (16 / 3 : ℂ))
    have hP : DifferentiableAt ℂ (fun z => nativePFPolynomial (-4) z) s := by
      unfold nativePFPolynomial
      fun_prop
    have hρ : DifferentiableAt ℂ nativeRho s := by
      unfold nativeRho
      exact (differentiableAt_const (5 : ℂ)).div (by fun_prop) hden
    have hrn : Complex.sqrt (s - 16 / 3) ≠ 0 := by
      rw [← positive_base_root]
      exact positivePieceRoot_ne_zero 0 hs (by norm_num)
    convert ((hρ.mul hP).div hR hrn).differentiableWithinAt using 1
    funext z
    exact congrArg (fun w => nativeRho z * nativePFPolynomial (-4) z / w) (positive_base_root z)
  exact hdiff.analyticOnNhd note9FullDomain_open

def compactDriftForm (s : ℂ) : ℂ := positiveBasePF s * positiveNote9Period s

def compactReturnLineIntegral (s z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, compactDriftForm (s + (t : ℂ) * (z - s)) * (z - s)

lemma compactDriftForm_analytic : AnalyticOnNhd ℂ compactDriftForm note9FullDomain :=
  positiveBasePF_analytic.mul positivePeriod_analytic

lemma compact_line_integral_first {s z : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ q ∈ closedBall s ‖z - s‖, DifferentiableAt ℂ compactDriftForm q)
    (hB : ∀ q ∈ closedBall s ‖z - s‖, ‖deriv compactDriftForm q‖ ≤ C) :
    ‖compactReturnLineIntegral s z - compactDriftForm s * (z - s)‖ ≤ C * ‖z - s‖ ^ 2 := by
  have hs : s ∈ closedBall s ‖z - s‖ := mem_closedBall_self (norm_nonneg _)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      s + (t : ℂ) * (z - s) ∈ closedBall s ‖z - s‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖compactDriftForm (s + (t : ℂ) * (z - s)) - compactDriftForm s‖ ≤ C * ‖z - s‖ := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le hD hB (convex_closedBall s ‖z - s‖)
      hs (hseg t ht)
    apply hh.trans
    gcongr
    simpa only [mem_closedBall, dist_eq_norm] using hseg t ht
  have hci : ContinuousOn (fun t : ℝ => compactDriftForm (s + (t : ℂ) * (z - s)))
      (Icc (0 : ℝ) 1) := by
    intro t ht
    have hp : Continuous (fun u : ℝ => s + (u : ℂ) * (z - s)) := by fun_prop
    have hh : ContinuousAt (compactDriftForm ∘ (fun u : ℝ => s + (u : ℂ) * (z - s))) t :=
      ContinuousAt.comp (f := fun u : ℝ => s + (u : ℂ) * (z - s))
        (g := compactDriftForm) (x := t) (hD _ (hseg t ht)).continuousAt hp.continuousAt
    exact hh.continuousWithinAt
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => (compactDriftForm (s + (t : ℂ) * (z - s)) -
      compactDriftForm s) * (z - s)) (a := (0 : ℝ)) (b := 1) (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ⟨ht.1.le, ht.2⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hL t ht') (norm_nonneg (z - s)))
  have hid : compactReturnLineIntegral s z - compactDriftForm s * (z - s) =
      ∫ t : ℝ in (0 : ℝ)..1,
        (compactDriftForm (s + (t : ℂ) * (z - s)) - compactDriftForm s) * (z - s) := by
    unfold compactReturnLineIntegral
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub
      ((hci.mul_const (z - s)).intervalIntegrable_of_Icc (by norm_num))
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => compactDriftForm s * (z - s))
        volume 0 1)]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hid]
  simpa only [sub_zero, abs_one, mul_one, pow_two, mul_assoc] using hInt


def compactReturnAlgebraRemainder (Z : Fin 8 → ℂ) : ℂ :=
  let e := Z 0
  let J := Z 1
  let L := Z 2
  let k := Z 3
  let B := Z 4
  let rA := Z 5
  let rS := Z 6
  let rJ := Z 7
  let CX := J * B + k * J ^ 2 / 2
  let d₁ := 2 * J * L + rS * e
  let d₀ := -2 * J + e * d₁
  let v₃ := J * L ^ 2 + rS * L * e / 2 - k * J * d₀ ^ 2 / 8 + rJ * e
  rS * L / 2 + rJ - k * J * d₁ * (d₀ - 2 * J) / 8 +
    L * v₃ - CX * J * L + CX * e * v₃ + rA * J - rA * J * L * e + rA * e ^ 2 * v₃

set_option maxHeartbeats 1600000 in
-- All cancellations are polynomial, including the PF coefficient one quarter.
lemma compact_return_algebra_identity (e J L k B rA rS rJ : ℂ) (he : e ≠ 0) :
    let CX := J * B + k * J ^ 2 / 2
    let D := -2 * J * e + 2 * J * L * e ^ 2 + rS * e ^ 3
    let U := L + CX * e + rA * e ^ 2
    let V := J + (L / 2) * D - k * J * D ^ 2 / 8 + rJ * e ^ 3
    (V - J) / e + U * V - J ^ 2 * B * e =
      e ^ 2 * compactReturnAlgebraRemainder ![e, J, L, k, B, rA, rS, rJ] := by
  dsimp [compactReturnAlgebraRemainder]
  field_simp
  ring

lemma exists_compact_return_algebra_bound (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : Fin 8 → ℂ, (∀ i, ‖Z i‖ ≤ H) →
      ‖compactReturnAlgebraRemainder Z‖ ≤ C := by
  have hc : Continuous compactReturnAlgebraRemainder := by
    unfold compactReturnAlgebraRemainder
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 8 → ℂ) H).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro Z hZ
  apply (hC Z ?_).trans (le_max_left _ _)
  simpa only [mem_closedBall, dist_zero_right] using (pi_norm_le_iff_of_nonneg hH).mpr hZ

set_option maxHeartbeats 1600000 in
-- Bounded rescaled Taylor remainders give a uniform polynomial remainder.
theorem exists_compact_return_defect_constant (H C Ct D₀ : ℝ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hCt : 0 ≤ Ct) (hD₀ : 0 ≤ D₀) :
    ∃ E : ℝ, 0 < E ∧ ∀ (x U D J L k B Jz : ℂ), 1 ≤ ‖x‖ →
      ‖J‖ ≤ H → ‖L‖ ≤ H → ‖k‖ ≤ H → ‖B‖ ≤ H →
      ‖U - L - (J * B + k * J ^ 2 / 2) / x‖ ≤ C / ‖x‖ ^ 2 →
      ‖D + 2 * J / x - 2 * J * L / x ^ 2‖ ≤ C / ‖x‖ ^ 3 →
      ‖D‖ ≤ D₀ / ‖x‖ →
      ‖Jz - J - (L / 2) * D + k * J * D ^ 2 / 8‖ ≤ Ct * ‖D‖ ^ 3 →
      ‖(x + U) * Jz - x * J - J ^ 2 * B / x‖ ≤ E / ‖x‖ ^ 2 := by
  let H' := H + C + Ct * D₀ ^ 3 + 1
  have hHp : 0 ≤ H' := by dsimp [H']; positivity
  obtain ⟨E, hE, hbound⟩ := exists_compact_return_algebra_bound H' hHp
  refine ⟨E, hE, ?_⟩
  intro x U D J L k B Jz hx hJ hL hk hB hU hS hD hT
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  let e := x⁻¹
  have he : e ≠ 0 := inv_ne_zero hx0
  have heN : ‖e‖ = ‖x‖⁻¹ := norm_inv x
  have he1 : ‖e‖ ≤ 1 := by rw [heN]; exact inv_le_one_of_one_le₀ hx
  let rA := (U - L - (J * B + k * J ^ 2 / 2) / x) / e ^ 2
  let rS := (D + 2 * J / x - 2 * J * L / x ^ 2) / e ^ 3
  let rJ := (Jz - J - (L / 2) * D + k * J * D ^ 2 / 8) / e ^ 3
  have hNA : ‖rA‖ ≤ C := by
    dsimp only [rA]
    rw [norm_div, norm_pow]
    calc
      _ ≤ (C / ‖x‖ ^ 2) / ‖e‖ ^ 2 := by gcongr
      _ = _ := by rw [heN]; field_simp
  have hNS : ‖rS‖ ≤ C := by
    dsimp only [rS]
    rw [norm_div, norm_pow]
    calc
      _ ≤ (C / ‖x‖ ^ 3) / ‖e‖ ^ 3 := by gcongr
      _ = _ := by rw [heN]; field_simp
  have hNJ : ‖rJ‖ ≤ Ct * D₀ ^ 3 := by
    dsimp only [rJ]
    rw [norm_div, norm_pow]
    calc
      _ ≤ (Ct * ‖D‖ ^ 3) / ‖e‖ ^ 3 := by gcongr
      _ ≤ (Ct * (D₀ / ‖x‖) ^ 3) / ‖e‖ ^ 3 := by gcongr
      _ = _ := by rw [heN]; field_simp
  have ha : U = L + (J * B + k * J ^ 2 / 2) * e + rA * e ^ 2 := by
    dsimp [rA, e]
    field_simp
    ring
  have hs : D = -2 * J * e + 2 * J * L * e ^ 2 + rS * e ^ 3 := by
    dsimp [rS, e]
    field_simp
    ring
  have hj : Jz = J + (L / 2) * D - k * J * D ^ 2 / 8 + rJ * e ^ 3 := by
    dsimp [rJ]
    field_simp
    ring
  let Z : Fin 8 → ℂ := ![e, J, L, k, B, rA, rS, rJ]
  have hZ : ∀ i, ‖Z i‖ ≤ H' := by
    intro i
    fin_cases i
    all_goals dsimp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
    all_goals dsimp [H']
    all_goals nlinarith [mul_nonneg hCt (pow_nonneg hD₀ 3)]
  have hAlg := compact_return_algebra_identity e J L k B rA rS rJ he
  dsimp only at hAlg
  rw [← hs, ← ha, ← hj] at hAlg
  have hid : (x + U) * Jz - x * J - J ^ 2 * B / x =
      e ^ 2 * compactReturnAlgebraRemainder Z := by
    rw [← hAlg]
    dsimp only [e]
    field_simp
    ring
  rw [hid, norm_mul, norm_pow]
  calc
    _ ≤ ‖e‖ ^ 2 * E := mul_le_mul_of_nonneg_left (hbound Z hZ) (sq_nonneg _)
    _ = _ := by rw [heN]; ring


def compactStaticData (s : ℂ) : Fin 4 → ℂ :=
  ![positiveNote9Period s, positiveNote9ReciprocalPeriod s, nativeRho s, positiveBasePF s]

lemma compactStaticData_continuous : ContinuousOn compactStaticData note9FullDomain := by
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact positivePeriod_analytic.continuousOn
  · exact fun s hs => (positiveReciprocal_hasDerivAt hs).continuousAt.continuousWithinAt
  · change ContinuousOn nativeRho note9FullDomain
    intro s hs
    obtain ⟨hs0, hs4⟩ := fullDomain_bad_parameters hs
    have h3 : 3 * s + 4 ≠ 0 := by
      intro he
      apply hs4
      linear_combination he / 3
    have hh : ContinuousAt (fun z : ℂ => 5 / (3 * z * (3 * z + 4))) s :=
      continuousAt_const.div (by fun_prop)
        (mul_ne_zero (mul_ne_zero (by norm_num) hs0) h3)
    exact hh.continuousWithinAt
  · exact positiveBasePF_analytic.continuousOn

set_option maxHeartbeats 800000 in
-- Compact tube bounds are obtained from the actual analytic period and actual drift form.
theorem exists_compact_analytic_bounds (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ ε H Ct Cg : ℝ,
    0 < ε ∧ 0 < H ∧ 0 ≤ Ct ∧ 0 ≤ Cg ∧
    (∀ s ∈ K, ∀ i, ‖compactStaticData s i‖ ≤ H) ∧
    ∀ s ∈ K, ∀ z : ℂ, ‖z - s‖ ≤ ε →
      (closedBall s ‖z - s‖ ⊆ note9FullDomain) ∧
      ‖positiveNote9Period z - positiveNote9Period s -
        (positiveNote9ReciprocalPeriod s / 2) * (z - s) +
        nativeRho s * positiveNote9Period s * (z - s) ^ 2 / 8‖ ≤ Ct * ‖z - s‖ ^ 3 ∧
      ‖compactReturnLineIntegral s z - compactDriftForm s * (z - s)‖ ≤ Cg * ‖z - s‖ ^ 2 := by
  obtain ⟨ε, hε, hTube, hDomain⟩ := exists_compact_parameter_tube K hK hsub
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (compactStaticData_continuous.mono (hsub.trans compactReturnDomain_subset))
  obtain ⟨Ct, hCt⟩ := hTube.exists_bound_of_continuousOn
    (positivePeriod_analytic.deriv.deriv.deriv.continuousOn.mono hDomain)
  obtain ⟨Cg, hCg⟩ := hTube.exists_bound_of_continuousOn
    (compactDriftForm_analytic.deriv.continuousOn.mono hDomain)
  refine ⟨ε, max H 1, max Ct 0, max Cg 0, hε,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _), le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro s hs i
    exact (norm_le_pi_norm (compactStaticData s) i).trans
      ((hH s hs).trans (le_max_left _ _))
  intro s hs z hz
  have hball : closedBall s ‖z - s‖ ⊆ cthickening ε K := by
    intro q hq
    apply mem_cthickening_of_dist_le q s ε K hs
    exact ((mem_closedBall.mp hq)).trans hz
  have hfull := hball.trans hDomain
  refine ⟨hfull, ?_, ?_⟩
  · have hT := compact_complex_taylor_two (le_max_right Ct 0)
      (fun q hq => (positivePeriod_analytic q (hfull hq)).differentiableAt.hasDerivAt)
      (fun q hq => (positivePeriod_analytic.deriv q (hfull hq)).differentiableAt.hasDerivAt)
      (fun q hq => (positivePeriod_analytic.deriv.deriv q (hfull hq)).differentiableAt.hasDerivAt)
      (fun q hq => (hCt q (hball hq)).trans (le_max_left _ _))
    have hPF : deriv (deriv positiveNote9Period) s = -nativeRho s * positiveNote9Period s / 4 := by
      linear_combination positivePeriod_pf (compactReturnDomain_subset (hsub hs))
    rw [(positivePeriod_hasDerivAt (compactReturnDomain_subset (hsub hs))).deriv, hPF] at hT
    convert hT using 1
    congr 1
    ring
  · exact compact_line_integral_first (le_max_right Cg 0)
      (fun q hq => (compactDriftForm_analytic q (hfull hq)).differentiableAt)
      (fun q hq => (hCg q (hball hq)).trans (le_max_left _ _))


lemma compact_base_root_im_lower {s : ℂ} (hs : s ∈ compactReturnDomain) :
    (1 / 2 : ℝ) ≤ (positivePieceRoot 0 s 0).im := by
  rw [positive_base_root]
  have hi := PainleveNativeLowerContour.lowerSqrt_im_pos_of_im_pos
    (show 0 < (s - 16 / 3).im by simpa using hs.1)
  have he := congrArg Complex.re (PainleveNativeLowerContour.lowerSqrt_square (s - 16 / 3))
  norm_num [pow_two, Complex.mul_re] at he
  have hre : s.re < 5 := (Complex.re_le_norm s).trans_lt hs.2
  nlinarith [sq_nonneg (Complex.sqrt (s - 16 / 3)).re]

set_option maxHeartbeats 800000 in
-- The actual short segment integral cancels precisely the retained first drift.
lemma compact_short_correction_bound {H C Cg D₀ : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hCg : 0 ≤ Cg) (_hD₀ : 0 ≤ D₀)
    {x D J L B I : ℂ} (hx : 1 ≤ ‖x‖) (hJ : ‖J‖ ≤ H) (hL : ‖L‖ ≤ H) (hB : ‖B‖ ≤ H)
    (hS : ‖D + 2 * J / x - 2 * J * L / x ^ 2‖ ≤ C / ‖x‖ ^ 3)
    (hD : ‖D‖ ≤ D₀ / ‖x‖) (hI : ‖I - B * J * D‖ ≤ Cg * ‖D‖ ^ 2) :
    ‖I + 2 * J ^ 2 * B / x‖ ≤
      (Cg * D₀ ^ 2 + H ^ 2 * (2 * H ^ 2 + C)) / ‖x‖ ^ 2 := by
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  have hρ : ‖x‖ ^ 2 ≤ ‖x‖ ^ 3 := by nlinarith [sq_nonneg ‖x‖]
  have hcube : C / ‖x‖ ^ 3 ≤ C / ‖x‖ ^ 2 :=
    div_le_div_of_nonneg_left hC (by positivity) hρ
  have hlead : ‖D + 2 * J / x‖ ≤ (2 * H ^ 2 + C) / ‖x‖ ^ 2 := by
    have hid : D + 2 * J / x =
        (D + 2 * J / x - 2 * J * L / x ^ 2) + 2 * J * L / x ^ 2 := by ring
    rw [hid]
    apply (norm_add_le _ _).trans
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    calc
      _ ≤ C / ‖x‖ ^ 2 + 2 * H * H / ‖x‖ ^ 2 := by
        gcongr
        exact hS.trans hcube
      _ = _ := by ring
  have hBJ : ‖B * J‖ ≤ H ^ 2 := by
    rw [norm_mul]
    exact (mul_le_mul hB hJ (norm_nonneg _) hH).trans_eq (by ring)
  have hid : I + 2 * J ^ 2 * B / x = (I - B * J * D) + B * J * (D + 2 * J / x) := by ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  calc
    _ ≤ Cg * (D₀ / ‖x‖) ^ 2 + H ^ 2 * ((2 * H ^ 2 + C) / ‖x‖ ^ 2) := by
      gcongr
      exact hI.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg D) hD 2) hCg)
    _ = _ := by ring

lemma compact_cycle_nontrivial {a M C d b : ℝ} {s x : ℂ}
    {f : Fin 7 → PrefixSpace} (hC : 0 ≤ C) (hd : 0 < d) (hb : 0 ≤ b)
    (hs : ‖s‖ ≤ 5) (hx : 1 ≤ ‖x‖)
    (hi : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ‖(positivePieceRoot i s t)⁻¹‖ ≤ b)
    (hgap : d ≤ ‖positivePeriodJet s‖)
    (hbig : 2 * (C + compactProfileOneBound b + 1) / d ≤ ‖x‖)
    (hf : IsActualCompactCycle a M s x f)
    (he : ‖prefixCurveState (f 6) 1 - compactApproximateState 6 s x 1‖ ≤ C / ‖x‖ ^ 2) :
    prefixCurveX x (f 6) 1 ≠ x := by
  intro heq
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hEs : actualNativeEnergy .upper x = s := by
    have hh := (hf.2.2 0).2.2.2.2 0 (by norm_num)
    have hhe := hh.2.2.2.1
    rwa [(compact_cycle_base hf).1, (compact_cycle_base hf).2] at hhe
  have hS : prefixCurveS s x (f 6) 1 = s := by
    rw [← (compact_cycle_endpoint hf).2.2, heq, hEs]
  have hA : prefixCurveState (f 6) 1 0 = 0 := by
    change x + prefixCurveState (f 6) 1 0 = x at heq
    linear_combination heq
  have hB : prefixCurveState (f 6) 1 1 = 0 := by
    change s + prefixCurveState (f 6) 1 1 / x = s at hS
    have hh : prefixCurveState (f 6) 1 1 / x = 0 := by linear_combination hS
    exact (div_eq_zero_iff.mp hh).resolve_right hx0
  have hstate : prefixCurveState (f 6) 1 = 0 := by
    ext i
    fin_cases i
    · exact hA
    · exact hB
  rw [hstate, zero_sub, norm_neg] at he
  have hOne := (compactProfile_bounds hb hs hi 6 (t := 1) (by norm_num)).2
  have hprofile : ‖compactProfileZero 6 s 1‖ ≤
      C / ‖x‖ ^ 2 + compactProfileOneBound b / ‖x‖ := by
    calc
      _ = ‖compactApproximateState 6 s x 1 - x⁻¹ • compactProfileOne 6 s 1‖ := by
        congr 1
        unfold compactApproximateState
        module
      _ ≤ ‖compactApproximateState 6 s x 1‖ + ‖x⁻¹ • compactProfileOne 6 s 1‖ := norm_sub_le _ _
      _ ≤ C / ‖x‖ ^ 2 + ‖x⁻¹‖ * compactProfileOneBound b := by rw [norm_smul]; gcongr
      _ = _ := by rw [norm_inv]; ring
  have hρ : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
  have hbound : d ≤ (C + compactProfileOneBound b) / ‖x‖ := by
    calc
      d ≤ ‖positivePeriodJet s‖ := hgap
      _ ≤ ‖compactProfileZero 6 s 1‖ := compactPeriodJet_norm_le_end s
      _ ≤ C / ‖x‖ ^ 2 + compactProfileOneBound b / ‖x‖ := hprofile
      _ ≤ C / ‖x‖ + compactProfileOneBound b / ‖x‖ := by
        gcongr
      _ = _ := by ring
  have hmul := (le_div_iff₀ hxp).mp hbound
  have hbig' := (div_le_iff₀ hd).mp hbig
  have hOne0 : 0 ≤ compactProfileOneBound b := by unfold compactProfileOneBound; positivity
  nlinarith

set_option maxHeartbeats 2400000 in
-- One actual compact return, with inherited ordinary jet and the corrected order-two defect.
theorem exists_actual_compact_positive_return (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ a M R T C : ℝ,
    0 < a ∧ 0 < M ∧ R = 8 * M ∧ 0 < T ∧ 0 < C ∧
    ∀ s x : ℂ, s ∈ K → T ≤ ‖x‖ → x.im < -(R + 1) →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = positivePieceRoot 0 s 0 →
      ∃ f : Fin 7 → PrefixSpace, IsActualCompactCycle a M s x f ∧
        prefixCurveX x (f 6) 1 ≠ x ∧
        AnalyticAt ℂ (actualNativeSolution .upper) (prefixCurveX x (f 6) 1) ∧
        actualNativeSolution .upper (prefixCurveX x (f 6) 1) = -4 ∧
        actualNativeEnergy .upper (prefixCurveX x (f 6) 1) ∈ note9FullDomain ∧
        deriv (actualNativeSolution .upper) (prefixCurveX x (f 6) 1) =
          positivePieceRoot 0 (actualNativeEnergy .upper (prefixCurveX x (f 6) 1)) 0 ∧
        (∀ i t, t ∈ Icc (0 : ℝ) 1 →
          (actualNativeSolution .upper (prefixCurveX x (f i) t) = -4 ↔
            (i = 0 ∧ t = 0) ∨ (i = 6 ∧ t = 1))) ∧
        ‖prefixCurveX x (f 6) 1 - x - positiveNote9ReciprocalPeriod s -
          positiveTimeCorrection s / x‖ ≤ C / ‖x‖ ^ 2 ∧
        ‖actualNativeEnergy .upper (prefixCurveX x (f 6) 1) - s + 2 * positiveNote9Period s / x -
          2 * positiveNote9Period s * positiveNote9ReciprocalPeriod s / x ^ 2‖ ≤ C / ‖x‖ ^ 3 ∧
        ‖prefixCurveX x (f 6) 1 *
            positiveNote9Period (actualNativeEnergy .upper (prefixCurveX x (f 6) 1)) -
          x * positiveNote9Period s - positiveNote9Period s ^ 2 * positiveBasePF s / x‖ ≤
            C / ‖x‖ ^ 2 ∧
        ‖prefixCurveX x (f 6) 1 *
            positiveNote9Period (actualNativeEnergy .upper (prefixCurveX x (f 6) 1)) -
          x * positiveNote9Period s +
          compactReturnLineIntegral s (actualNativeEnergy .upper (prefixCurveX x (f 6) 1)) / 2‖ ≤
            C / ‖x‖ ^ 2 := by
  obtain ⟨a, M, R, T₀, C, ha, hM, hR, hT₀, hC, hcycle⟩ :=
    exists_actual_compact_second_order_cycles K hK hsub
  obtain ⟨ε, H, Ct, Cg, hε, hH, hCt, hCg, hStatic, hAna⟩ := exists_compact_analytic_bounds K hK hsub
  obtain ⟨b, hb, _hb1, hgap⟩ := exists_compact_root_gap K hK
    (hsub.trans compactReturnDomain_subset)
  obtain ⟨d, hd, hJet⟩ := exists_compact_period_jet_gap K hK
    (hsub.trans compactReturnDomain_subset)
  let D₀ := 7 * M
  have hD₀ : 0 ≤ D₀ := by positivity
  obtain ⟨E, hE, hDefect⟩ := exists_compact_return_defect_constant H C Ct D₀
    hH.le hC.le hCt hD₀
  let Cg' := Cg * D₀ ^ 2 + H ^ 2 * (2 * H ^ 2 + C)
  have hCg' : 0 ≤ Cg' := by dsimp [Cg']; positivity
  let C' := max C (E + Cg' / 2) + 1
  have hC' : 0 < C' := by have := le_max_left C (E + Cg' / 2); dsimp [C']; linarith
  have hCC' : C ≤ C' := by dsimp [C']; linarith [le_max_left C (E + Cg' / 2)]
  have hEC' : E + Cg' / 2 ≤ C' := by
    dsimp [C']; linarith [le_max_right C (E + Cg' / 2)]
  let T := max T₀ (max 1 (max (D₀ / ε)
    (max (4 * D₀ / b) (2 * (C + compactProfileOneBound (1 / b) + 1) / d))))
  refine ⟨a, M, R, T, C', ha, hM, hR, hT₀.trans_le (le_max_left _ _), hC', ?_⟩
  intro s x hs hx him ha0 hh0 hv0
  have hxT₀ : T₀ ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxε : D₀ / ε ≤ ‖x‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have htail : max (4 * D₀ / b) (2 * (C + compactProfileOneBound (1 / b) + 1) / d) ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxV : 4 * D₀ / b ≤ ‖x‖ := (le_max_left _ _).trans htail
  have hxJ : 2 * (C + compactProfileOneBound (1 / b) + 1) / d ≤ ‖x‖ :=
    (le_max_right _ _).trans htail
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx1
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hsH := compactReturnDomain_subset (hsub hs)
  obtain ⟨f, hf, he⟩ := hcycle s x hs hxT₀ him ha0 hh0 hv0
  let z := prefixCurveX x (f 6) 1
  let σ := actualNativeEnergy .upper z
  have hend := compact_cycle_endpoint hf
  have hBstate : ‖prefixCurveState (f 6) 1 1‖ ≤ D₀ :=
    (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm (f 6) 1).trans (hf.2.2 6).1)
  have hδ : ‖σ - s‖ ≤ D₀ / ‖x‖ := by
    change ‖actualNativeEnergy .upper (prefixCurveX x (f 6) 1) - s‖ ≤ _
    rw [hend.2.2]
    simpa only [prefixCurveS, add_sub_cancel_left, norm_div] using
      div_le_div_of_nonneg_right hBstate hxp.le
  have hδε : ‖σ - s‖ ≤ ε := hδ.trans ((div_le_iff₀ hxp).mpr
    (by nlinarith [(div_le_iff₀ hε).mp hxε]))
  obtain ⟨hball, hTaylor, hIntegral⟩ := hAna s hs σ hδε
  have hσ : σ ∈ note9FullDomain := hball (by simp [mem_closedBall, dist_eq_norm])
  have hi (i : Fin 7) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(positivePieceRoot i s t)⁻¹‖ ≤ 1 / b := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hb (hgap s hs i t ht)
  have hnon := compact_cycle_nontrivial hC.le hd (by positivity : 0 ≤ 1 / b)
    (hsub hs).2.le hx1 hi (hJet s hs) hxJ hf (he 6 1 (by norm_num))
  have hvel : deriv (actualNativeSolution .upper) z = compactCurveV 6 s x (f 6) 1 :=
    ((hf.2.2 6).2.2.2.2 1 (by norm_num)).2.2.1
  have hvdiff : ‖deriv (actualNativeSolution .upper) z - positivePieceRoot 0 s 0‖ ≤ 1 / 4 := by
    rw [hvel]
    dsimp only [compactCurveV]
    rw [show positivePieceRoot (6 : Fin 7) s 1 = positivePieceRoot 0 s 0 from
      positivePieceRoot_join 6 hsH]
    apply (anchored_root_difference_reference (positivePieceRoot_ne_zero 0 hsH (by norm_num))
      hx0 (prefixCurveState (f 6) 1 1)).trans
    calc
      _ ≤ D₀ / (‖x‖ * b) := by
        gcongr
        exact hgap s hs 0 0 (by norm_num)
      _ ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by
        nlinarith [(div_le_iff₀ hb).mp hxV])
  have hvim : 0 < (deriv (actualNativeSolution .upper) z).im := by
    have hh := (abs_le.mp (Complex.abs_im_le_norm
      (deriv (actualNativeSolution .upper) z - positivePieceRoot 0 s 0))).1
    rw [Complex.sub_im] at hh
    linarith [compact_base_root_im_lower (hsub hs)]
  have hsheet : deriv (actualNativeSolution .upper) z = positivePieceRoot 0 σ 0 :=
    actual_positive_entrance_sheet hend.2.1 hσ.1 hvim
  have hJ : ‖positiveNote9Period s‖ ≤ H := hStatic s hs 0
  have hL : ‖positiveNote9ReciprocalPeriod s‖ ≤ H := hStatic s hs 1
  have hk : ‖nativeRho s‖ ≤ H := hStatic s hs 2
  have hB : ‖positiveBasePF s‖ ≤ H := hStatic s hs 3
  obtain ⟨hA, hS⟩ := compact_cycle_endpoint_expansion hx0 hf (he 6 1 (by norm_num))
  have hA' : ‖(z - x) - positiveNote9ReciprocalPeriod s -
      (positiveNote9Period s * positiveBasePF s + nativeRho s * positiveNote9Period s ^ 2 / 2) /
        x‖ ≤ C / ‖x‖ ^ 2 := by
    simpa only [z, positiveTimeCorrection_identity hsH] using hA
  have hDef := hDefect x (z - x) (σ - s) (positiveNote9Period s)
    (positiveNote9ReciprocalPeriod s) (nativeRho s) (positiveBasePF s) (positiveNote9Period σ)
    hx1 hJ hL hk hB hA' hS hδ hTaylor
  have hDef' : ‖z * positiveNote9Period σ - x * positiveNote9Period s -
      positiveNote9Period s ^ 2 * positiveBasePF s / x‖ ≤ E / ‖x‖ ^ 2 := by
    convert hDef using 1
    congr 1
    ring
  have hCorr := compact_short_correction_bound hH.le hC.le hCg hD₀ hx1 hJ hL hB
    hS hδ hIntegral
  have hCorrected : ‖z * positiveNote9Period σ - x * positiveNote9Period s +
      compactReturnLineIntegral s σ / 2‖ ≤ (E + Cg' / 2) / ‖x‖ ^ 2 := by
    have hid : z * positiveNote9Period σ - x * positiveNote9Period s +
        compactReturnLineIntegral s σ / 2 =
      (z * positiveNote9Period σ - x * positiveNote9Period s -
        positiveNote9Period s ^ 2 * positiveBasePF s / x) +
      (compactReturnLineIntegral s σ + 2 * positiveNote9Period s ^ 2 * positiveBasePF s / x) /
        2 := by
      ring
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_div, Complex.norm_ofNat]
    calc
      _ ≤ E / ‖x‖ ^ 2 + (Cg' / ‖x‖ ^ 2) / 2 := by gcongr
      _ = _ := by ring
  refine ⟨f, hf, hnon, hend.1, hend.2.1, hσ, hsheet, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t ht
    rw [((hf.2.2 i).2.2.2.2 t ht).2.1]
    exact positive_base_first_hit i ht
  · exact hA.trans (div_le_div_of_nonneg_right hCC' (by positivity))
  · exact hS.trans (div_le_div_of_nonneg_right hCC' (by positivity))
  · exact hDef'.trans (div_le_div_of_nonneg_right (by linarith : E ≤ C') (by positivity))
  · exact hCorrected.trans (div_le_div_of_nonneg_right hEC' (by positivity))

end WP.Analysis.PainleveCompactReturn
