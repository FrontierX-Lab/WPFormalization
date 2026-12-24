import Papers.WP.Proof.Analysis.Painleve.CCH.ActualMacroscopicCompactIteration

/-! Absolute corrected-Q budgets and finite Euler stability, with the true drift retained. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveBulkAdiabatic
open Complex Set Filter Metric MeasureTheory Finset
open PainleveFiniteBulk PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix
open PainlevePositiveSuffix PainleveCriticalSegment PainleveNativeElliptic
open PainleveNote9FullDomain PainleveNativeActual PainleveNativeEnergy PainleveOriginalContour
open PainleveBorel
open scoped Topology NNReal

def correctedCompactQ (X : ℕ → ℂ) (m : ℕ) : ℂ :=
  X m * positiveNote9Period (upperEnergy (X m)) +
    (∑ k ∈ range m, compactReturnLineIntegral (upperEnergy (X k))
      (upperEnergy (X (k + 1)))) / 2

lemma correctedCompactQ_zero (X : ℕ → ℂ) :
    correctedCompactQ X 0 = X 0 * positiveNote9Period (upperEnergy (X 0)) := by
  simp [correctedCompactQ]

lemma correctedCompactQ_telescope (X : ℕ → ℂ) (m : ℕ) :
    correctedCompactQ X m - correctedCompactQ X 0 =
      ∑ k ∈ range m, (X (k + 1) * positiveNote9Period (upperEnergy (X (k + 1))) -
        X k * positiveNote9Period (upperEnergy (X k)) +
          compactReturnLineIntegral (upperEnergy (X k)) (upperEnergy (X (k + 1))) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    rw [← ih]
    simp only [correctedCompactQ, sum_range_succ]
    ring

theorem finite_correctedQ_budget {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (X : ℕ → ℂ) (m : ℕ)
    (hs : ∀ k < m, ActualCompactStep C (X k) (X (k + 1)))
    (hn : ∀ k < m, ρ / 2 ≤ ‖X k‖) :
    ‖correctedCompactQ X m - correctedCompactQ X 0‖ ≤ 4 * C * m / ρ ^ 2 := by
  rw [correctedCompactQ_telescope]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ range m, (4 * C / ρ ^ 2) := by
      apply sum_le_sum
      intro k hk
      have hkm := mem_range.mp hk
      apply (hs k hkm).correctedQ.trans
      have hx : 0 < ‖X k‖ := lt_of_lt_of_le (by positivity) (hn k hkm)
      apply (div_le_iff₀ (sq_pos_of_pos hx)).mpr
      have hsq : ρ ^ 2 ≤ 4 * ‖X k‖ ^ 2 := by nlinarith [hn k hkm]
      have hh := mul_le_mul_of_nonneg_left hsq hC
      have hd := (le_div_iff₀ (sq_pos_of_pos hρ)).mpr hh
      convert hd using 1
      ring
    _ = _ := by simp; ring

lemma finite_correctedQ_scaled_budget {a C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (X : ℕ → ℂ) (m : ℕ) (hm : (m : ℝ) ≤ a * ρ)
    (hs : ∀ k < m, ActualCompactStep C (X k) (X (k + 1)))
    (hn : ∀ k < m, ρ / 2 ≤ ‖X k‖) :
    ‖correctedCompactQ X m - correctedCompactQ X 0‖ ≤ 4 * a * C / ρ := by
  apply (finite_correctedQ_budget hC hρ X m hs hn).trans
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * C by positivity)
  have hd := div_le_div_of_nonneg_right hh (sq_nonneg ρ)
  convert hd using 1
  field_simp

lemma unit_flow_increment_bound {a r B : ℝ} (ha : 0 ≤ a) {y : PrefixState}
    {f : PrefixSpace} (hf : IsUnitSlowFlow a r B y f)
    (hb : ∀ v : PrefixState, ‖v‖ ≤ r → ‖slowField (y + v)‖ ≤ B)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v) :
    ‖slowPath y f v - slowPath y f u‖ ≤ a * B * (v - u) := by
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
  have hd (t : ℝ) (ht : t ∈ Icc u v) : HasDerivWithinAt (slowPath y f)
      (a • slowField (slowPath y f t)) (Icc u v) t :=
    (hf.2.2.2 t (hsub ht)).mono hsub
  apply norm_image_sub_le_of_norm_deriv_le_segment' hd _ v ⟨huv, le_rfl⟩
  intro t _ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  gcongr
  apply hb
  simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hf t

lemma unit_flow_euler_bound {a r B D : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {y : PrefixState} {f : PrefixSpace} (hf : IsUnitSlowFlow a r B y f)
    (hb : ∀ v : PrefixState, ‖v‖ ≤ r → ‖slowField (y + v)‖ ≤ B)
    (hl : ∀ v w : PrefixState, ‖v‖ ≤ r → ‖w‖ ≤ r →
      ‖slowField (y + v) - slowField (y + w)‖ ≤ D * ‖v - w‖)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v) :
    ‖slowPath y f v - slowPath y f u - (v - u) • (a • slowField (slowPath y f u))‖ ≤
      a ^ 2 * D * B * (v - u) ^ 2 := by
  let U := slowPath y f
  let E := fun t : ℝ => U t - U u - (t - u) • (a • slowField (U u))
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
  have hd (t : ℝ) (ht : t ∈ Icc u v) : HasDerivWithinAt E
      (a • (slowField (U t) - slowField (U u))) (Icc u v) t := by
    have h₁ := ((hf.2.2.2 t (hsub ht)).mono hsub).sub_const (U u)
    have h₂ := ((hasDerivWithinAt_id t (Icc u v)).sub_const u).smul_const
      (a • slowField (U u))
    convert h₁.sub h₂ using 1
    · rfl
    · simp only [one_smul, smul_sub, U]
  have hbnd (t : ℝ) (ht : t ∈ Ico u v) :
      ‖a • (slowField (U t) - slowField (U u))‖ ≤ a ^ 2 * D * B * (v - u) := by
    have ht' : t ∈ Icc u v := Ico_subset_Icc_self ht
    have hf₁ : ‖f (prefixProjection t)‖ ≤ r := by
      simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hf t
    have hf₂ : ‖f (prefixProjection u)‖ ≤ r := by
      simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hf u
    have hLip := hl _ _ hf₁ hf₂
    have hU := unit_flow_increment_bound ha hf hb hu (hsub ht') ht.1
    have hn : ‖U t - U u‖ ≤ a * B * (t - u) := hU
    have hL : ‖slowField (U t) - slowField (U u)‖ ≤ D * ‖U t - U u‖ := by
      simpa only [U, slowPath, add_sub_add_left_eq_sub] using hLip
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    calc
      _ ≤ a * (D * ‖U t - U u‖) := mul_le_mul_of_nonneg_left hL ha
      _ ≤ a * (D * (a * B * (t - u))) := by gcongr
      _ ≤ a * (D * (a * B * (v - u))) := by gcongr; exact ht.2.le
      _ = _ := by ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hbnd v ⟨huv, le_rfl⟩
  have hE₀ : E u = 0 := by simp [E]
  rw [hE₀, sub_zero] at hh
  convert hh using 1
  ring

def compactScaledState (ρ : ℝ) (x : ℂ) : PrefixState := slowState (upperEnergy x) (x / ρ)
def compactEulerBound (H C : ℝ) : ℝ := 4 * (C + 2 * H ^ 2) + 2 * (C + 2 * H ^ 3) + 1

lemma compact_scaled_state_difference {ρ : ℝ} (hρ : 0 < ρ) (x y : ℂ) :
    ‖compactScaledState ρ y - compactScaledState ρ x‖ =
      max ‖upperEnergy y - upperEnergy x‖ (‖y - x‖ / ρ) := by
  have he : compactScaledState ρ y - compactScaledState ρ x =
      slowState (upperEnergy y - upperEnergy x) ((y - x) / ρ) := by
    ext i
    fin_cases i <;> simp [compactScaledState, slowState, sub_div]
  rw [he, slowState_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

lemma squared_radius_comparison {A ρ r : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ)
    (hr : ρ / 2 ≤ r) : A / r ^ 2 ≤ 4 * A / ρ ^ 2 := by
  calc
    _ ≤ A / (ρ / 2) ^ 2 := by gcongr
    _ = _ := by ring

lemma ActualCompactStep.euler_defect {H C ρ : ℝ} (hH : 1 ≤ H) (hC : 0 ≤ C)
    (hρ : 1 ≤ ρ) {x y : ℂ} (hx : 1 ≤ ‖x‖) (hxρ : ρ / 2 ≤ ‖x‖)
    (h : ActualCompactStep C x y)
    (hJ : ‖positiveNote9Period (upperEnergy x)‖ ≤ H)
    (hL : ‖positiveNote9ReciprocalPeriod (upperEnergy x)‖ ≤ H)
    (hCX : ‖positiveTimeCorrection (upperEnergy x)‖ ≤ 2 * H ^ 3) :
    ‖compactScaledState ρ y - compactScaledState ρ x -
        (1 / ρ : ℝ) • slowField (compactScaledState ρ x)‖ ≤ compactEulerBound H C / ρ ^ 2 := by
  have hρp : 0 < ρ := by linarith
  have hxp : 0 < ‖x‖ := by linarith
  have hxn : x ≠ 0 := norm_pos_iff.mp hxp
  have hρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρp.ne'
  let J := positiveNote9Period (upperEnergy x)
  let L := positiveNote9ReciprocalPeriod (upperEnergy x)
  let A := upperEnergy y - upperEnergy x + 2 * J / x
  let B := y - x - L
  have hA : ‖A‖ ≤ (C + 2 * H ^ 2) / ‖x‖ ^ 2 := by
    have hh := norm_le_three A (2 * J * L / x ^ 2) 0
    simp only [sub_zero, norm_zero, add_zero] at hh
    have h₀ : ‖A - 2 * J * L / x ^ 2‖ ≤ C / ‖x‖ ^ 3 := h.energy
    have h₁ : ‖2 * J * L / x ^ 2‖ ≤ 2 * H ^ 2 / ‖x‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow]
      norm_num
      apply div_le_div_of_nonneg_right _ (sq_nonneg ‖x‖)
      have hp := mul_le_mul hJ hL (norm_nonneg _) (by linarith : 0 ≤ H)
      nlinarith
    have h₂ : C / ‖x‖ ^ 3 ≤ C / ‖x‖ ^ 2 := by
      apply div_le_div_of_nonneg_left hC (sq_pos_of_pos hxp)
      nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sub_nonneg.mpr hx)]
    calc
      _ ≤ C / ‖x‖ ^ 2 + 2 * H ^ 2 / ‖x‖ ^ 2 := by linarith
      _ = _ := by ring
  have hB : ‖B‖ ≤ (C + 2 * H ^ 3) / ‖x‖ := by
    have hh := norm_le_three B (positiveTimeCorrection (upperEnergy x) / x) 0
    simp only [sub_zero, norm_zero, add_zero] at hh
    have h₀ : ‖B - positiveTimeCorrection (upperEnergy x) / x‖ ≤ C / ‖x‖ ^ 2 := h.time
    have h₁ : ‖positiveTimeCorrection (upperEnergy x) / x‖ ≤ 2 * H ^ 3 / ‖x‖ := by
      rw [norm_div]; gcongr
    have h₂ : C / ‖x‖ ^ 2 ≤ C / ‖x‖ := by
      apply div_le_div_of_nonneg_left hC hxp
      nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]
    calc
      _ ≤ C / ‖x‖ + 2 * H ^ 3 / ‖x‖ := by linarith
      _ = _ := by ring
  have he : compactScaledState ρ y - compactScaledState ρ x -
      (1 / ρ : ℝ) • slowField (compactScaledState ρ x) = slowState A (B / ρ) := by
    ext i
    fin_cases i <;>
      simp only [compactScaledState, slowField, slowState, Pi.sub_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.real_smul]
    · dsimp [A, J, L]
      push_cast
      field_simp [hρn, hxn]
      ring
    · dsimp [B, L]
      push_cast
      ring
  rw [he, slowState_norm]
  apply max_le
  · apply (hA.trans (squared_radius_comparison (by positivity) hρp hxρ)).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg ρ)
    dsimp [compactEulerBound]
    have hh : 0 ≤ C + 2 * H ^ 3 := by positivity
    linarith
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρp]
    have hbound := div_le_div_of_nonneg_right hB hρp.le
    have hn : (C + 2 * H ^ 3) / ‖x‖ / ρ ≤ 2 * (C + 2 * H ^ 3) / ρ ^ 2 := by
      calc
        _ ≤ (C + 2 * H ^ 3) / (ρ / 2) / ρ := by gcongr
        _ = _ := by ring
    apply (hbound.trans hn).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg ρ)
    dsimp [compactEulerBound]
    have hh : 0 ≤ C + 2 * H ^ 2 := by positivity
    linarith

lemma finite_euler_recurrence {a D E ρ : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hρ : 0 < ρ) (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (he₀ : e 0 = 0)
    (m : ℕ) (hm : (m : ℝ) ≤ a * ρ)
    (hrec : ∀ k < m, e (k + 1) ≤ (1 + D / ρ) * e k + E / ρ ^ 2) :
    ∀ k ≤ m, e k ≤ E * a * Real.exp (D * a) / ρ := by
  let g := fun k : ℕ => e (min k m)
  have hg₀ : 0 ≤ g 0 := he _
  have hstep (k : ℕ) (_hk : 0 ≤ k) :
      g (k + 1) ≤ (1 + D / ρ) * g k + E / ρ ^ 2 := by
    by_cases hkm : k < m
    · simpa only [g, min_eq_left (show k ≤ m by omega),
        min_eq_left (show k + 1 ≤ m by omega)] using hrec k hkm
    · simp only [g, min_eq_right (show m ≤ k by omega),
        min_eq_right (show m ≤ k + 1 by omega)]
      have hp : 0 ≤ D / ρ * e m := mul_nonneg (by positivity) (he m)
      have hq : 0 ≤ E / ρ ^ 2 := by positivity
      nlinarith
  intro k hk
  have hg := discrete_gronwall (n₀ := 0) (b := fun _ => E / ρ ^ 2)
    (c := fun _ => D / ρ) hg₀ hstep (fun _ _ => by positivity)
      (fun _ _ => by positivity) (Nat.zero_le k)
  have hkR : (k : ℝ) ≤ a * ρ := (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk).trans hm
  have hgzero : g 0 = 0 := by simp only [g, min_eq_left (Nat.zero_le _), he₀]
  simp only [g, min_eq_left hk, hgzero, Nat.Ico_zero_eq_range, sum_const, card_range,
    nsmul_eq_mul, zero_add] at hg
  have hcoeff : (k : ℝ) * (E / ρ ^ 2) ≤ E * a / ρ := by
    calc
      _ ≤ (a * ρ) * (E / ρ ^ 2) := by gcongr
      _ = _ := by field_simp
  have hexp : (k : ℝ) * (D / ρ) ≤ D * a := by
    calc
      _ ≤ (a * ρ) * (D / ρ) := by gcongr
      _ = _ := by field_simp
  calc
    e k ≤ ((k : ℝ) * (E / ρ ^ 2)) * Real.exp ((k : ℝ) * (D / ρ)) := hg
    _ ≤ (E * a / ρ) * Real.exp (D * a) := by gcongr
    _ = _ := by ring


def slowGrid (a ρ : ℝ) (k : ℕ) : ℝ := (k : ℝ) / (a * ρ)

lemma slowGrid_mem {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) {m k : ℕ}
    (hm : (m : ℝ) ≤ a * ρ) (hk : k ≤ m) : slowGrid a ρ k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold slowGrid; positivity, ?_⟩
  apply (div_le_one (mul_pos ha hρ)).mpr
  exact (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk).trans hm

lemma unit_flow_grid_defect {a r B D ρ : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hρ : 0 < ρ) {y : PrefixState} {f : PrefixSpace}
    (hf : IsUnitSlowFlow a r B y f)
    (hb : ∀ v : PrefixState, ‖v‖ ≤ r → ‖slowField (y + v)‖ ≤ B)
    (hl : ∀ v w : PrefixState, ‖v‖ ≤ r → ‖w‖ ≤ r →
      ‖slowField (y + v) - slowField (y + w)‖ ≤ D * ‖v - w‖)
    {m k : ℕ} (hm : (m : ℝ) ≤ a * ρ) (hk : k < m) :
    ‖slowPath y f (slowGrid a ρ (k + 1)) - slowPath y f (slowGrid a ρ k) -
      (1 / ρ : ℝ) • slowField (slowPath y f (slowGrid a ρ k))‖ ≤ D * B / ρ ^ 2 := by
  have hu := slowGrid_mem ha hρ hm (show k ≤ m by omega)
  have hv := slowGrid_mem ha hρ hm (show k + 1 ≤ m by omega)
  have hdiff : slowGrid a ρ (k + 1) - slowGrid a ρ k = 1 / (a * ρ) := by
    unfold slowGrid
    push_cast
    ring
  have huv : slowGrid a ρ k ≤ slowGrid a ρ (k + 1) := by
    have hp : 0 < 1 / (a * ρ) := by positivity
    linarith
  have he := unit_flow_euler_bound ha.le hB hD hf hb hl hu hv huv
  rw [hdiff, smul_smul] at he
  have hscale : 1 / (a * ρ) * a = 1 / ρ := by field_simp
  rw [hscale] at he
  convert he using 1
  field_simp

theorem finite_compact_euler_shadow {a r B D E ρ : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hρ : 0 < ρ)
    {y : PrefixState} {f : PrefixSpace} (hf : IsUnitSlowFlow a r B y f)
    (hb : ∀ v : PrefixState, ‖v‖ ≤ r → ‖slowField (y + v)‖ ≤ B)
    (hl : ∀ v w : PrefixState, ‖v‖ ≤ r → ‖w‖ ≤ r →
      ‖slowField (y + v) - slowField (y + w)‖ ≤ D * ‖v - w‖)
    (U : ℕ → PrefixState) (hU₀ : U 0 = y) (m : ℕ) (hm : (m : ℝ) ≤ a * ρ)
    (hTube : ∀ k ≤ m, ‖U k - y‖ ≤ r)
    (hStep : ∀ k < m,
      ‖U (k + 1) - U k - (1 / ρ : ℝ) • slowField (U k)‖ ≤ E / ρ ^ 2) :
    ∀ k ≤ m, ‖U k - slowPath y f (slowGrid a ρ k)‖ ≤
      (E + D * B) * a * Real.exp (D * a) / ρ := by
  let W := fun k => slowPath y f (slowGrid a ρ k)
  let e := fun k => ‖U k - W k‖
  have he₀ : e 0 = 0 := by
    simp only [e, W, slowGrid, Nat.cast_zero, zero_div, hU₀, unit_slow_initial hf,
      sub_self, norm_zero]
  apply finite_euler_recurrence ha.le hD (by positivity) hρ e (fun _ => norm_nonneg _) he₀ m hm
  intro k hk
  have hk₀ : k ≤ m := by omega
  have hfTube : ‖W k - y‖ ≤ r := unit_slow_tube hf _
  have hLip := hl (U k - y) (W k - y) (hTube k hk₀) hfTube
  rw [show y + (U k - y) = U k by abel,
    show y + (W k - y) = W k by abel,
    show (U k - y) - (W k - y) = U k - W k by abel] at hLip
  have htrue := hStep k hk
  have hflow := unit_flow_grid_defect ha hB hD hρ hf hb hl hm hk
  let A := U (k + 1) - U k - (1 / ρ : ℝ) • slowField (U k)
  let P := (1 / ρ : ℝ) • (slowField (U k) - slowField (W k))
  let F := W (k + 1) - W k - (1 / ρ : ℝ) • slowField (W k)
  have hA : ‖A‖ ≤ E / ρ ^ 2 := htrue
  have hF : ‖F‖ ≤ D * B / ρ ^ 2 := hflow
  have hP : ‖P‖ ≤ (D / ρ) * e k := by
    dsimp only [P]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / ρ)]
    calc
      _ ≤ (1 / ρ) * (D * ‖U k - W k‖) := by gcongr
      _ = _ := by dsimp [e]; ring
  have heq : U (k + 1) - W (k + 1) = A + (U k - W k) + P - F := by
    dsimp [A, P, F]
    rw [smul_sub]
    abel
  change ‖U (k + 1) - W (k + 1)‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖A + (U k - W k) + P‖ + ‖F‖ := norm_sub_le _ _
    _ ≤ (‖A + (U k - W k)‖ + ‖P‖) + ‖F‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖A‖ + ‖U k - W k‖) + ‖P‖) + ‖F‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((E / ρ ^ 2 + e k) + D / ρ * e k) + D * B / ρ ^ 2 := by gcongr
    _ = _ := by ring


end WP.Analysis.PainleveBulkAdiabatic
