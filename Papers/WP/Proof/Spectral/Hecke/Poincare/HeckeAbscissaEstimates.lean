import Papers.WP.Proof.Spectral.Hecke.Poincare.ConePressure
import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoUpperBound
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Estimates of the original critical exponent from the actual digit
series and its elementary integral bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Filter Set MeasureTheory
open scoped Topology UpperHalfPlane

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

theorem hecke_converges_mono {w s t : ℝ} (h : PoincareConverges w s) (hst : s ≤ t) :
    PoincareConverges w t := by
  unfold PoincareConverges at *
  exact h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) dist_nonneg))

theorem heckeExponent_le_of_converges {w s : ℝ} (hs : 0 ≤ s) (h : PoincareConverges w s) :
    heckeExponent w ≤ s :=
  csInf_le ⟨0,fun _ hz => hz.1⟩ ⟨hs,h⟩

theorem hecke_converges_of_lt_exponent {w s : ℝ}
    (hNE : ∃ t : ℝ, 0 ≤ t ∧ PoincareConverges w t) (h : heckeExponent w < s) :
    PoincareConverges w s := by
  obtain ⟨t,ht,hts⟩ := exists_lt_of_csInf_lt hNE h
  exact hecke_converges_mono ht.2 hts.le

theorem heckeExponent_ge_of_not_converges {w s : ℝ}
    (hNE : ∃ t : ℝ, 0 ≤ t ∧ PoincareConverges w t) (h : ¬PoincareConverges w s) :
    s ≤ heckeExponent w := le_of_not_gt (fun h' => h (hecke_converges_of_lt_exponent hNE h'))

private theorem pseries_integral_bounds {s : ℝ} (hs : 1/2 < s) :
    1/(2*s-1) ≤ (∑' n : ℕ, ((n:ℝ)+1)^(-2*s)) ∧
      (∑' n : ℕ, ((n:ℝ)+1)^(-2*s)) ≤ 1 + 1/(2*s-1) := by
  let f (x : ℝ) := x^(-2*s)
  have hExp : -2*s < -1 := by linarith
  have hAnti : AntitoneOn f (Ici (1:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have hNonneg (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : 0 ≤ f x :=
    Real.rpow_nonneg (zero_lt_one.trans hx).le _
  have hInt : ∫ x in Ioi (1:ℝ), f x = 1/(2*s-1) := by
    rw [show f = fun x : ℝ => x^(-2*s) from rfl,integral_Ioi_rpow_of_lt hExp zero_lt_one,Real.one_rpow]
    rw [show -2*s+1 = -(2*s-1) by ring,div_neg,neg_div,neg_neg]
  have hS : Summable (fun n : ℕ => f n) := Real.summable_nat_rpow.mpr hExp
  have hAnti' : AntitoneOn f (Ici ((1:ℕ):ℝ)) := by simpa only [Nat.cast_one] using hAnti
  have hNonneg' (x : ℝ) (hx : x ∈ Ioi ((1:ℕ):ℝ)) : 0 ≤ f x :=
    hNonneg x (by simpa only [Nat.cast_one] using hx)
  have hL := hAnti'.integral_le_tsum_comp_add 1 hS hNonneg'
  have hU := hAnti'.tsum_comp_add_le_integral 1
    (by simpa only [Nat.cast_one] using integrableOn_Ioi_rpow_of_lt hExp zero_lt_one) hNonneg'
  simp only [Nat.cast_one] at hL hU
  have hF : Summable (fun n : ℕ => f (n+1:ℕ)) := (summable_nat_add_iff 1).mpr hS
  have hTail : Summable (fun n : ℕ => f (n+1+1:ℕ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => f (n+1:ℕ)) 1).mpr hF
  have hSplit : (∑' n : ℕ, f (n+1:ℕ)) = 1 + (∑' n : ℕ, f (n+1+1:ℕ)) := by
    rw [tsum_eq_zero_add' hTail]
    simp [f]
  rw [hInt] at hL hU
  constructor
  · simpa only [Nat.cast_add,Nat.cast_one,f] using hL
  · calc
      _ = ∑' n : ℕ, f (n+1:ℕ) := by simp only [f,Nat.cast_add,Nat.cast_one]
      _ = _ := hSplit
      _ ≤ _ := add_le_add (le_refl 1) hU

private theorem digit_sum_upper {q s : ℝ} (hq : 0 < q) (hs : 1/2 < s) :
    (∑' d, scaledDigitWeight q s d) ≤ q^(-2*s) * (2 + (s-1/2)⁻¹) := by
  rw [scaledDigitWeight_tsum hq hs]
  have hp := (pseries_integral_bounds hs).2
  have hx : 2 * (1+1/(2*s-1)) = 2+(s-1/2)⁻¹ := by
    have h : 2*s-1 = 2*(s-1/2) := by ring
    rw [h,one_div,mul_inv]
    ring
  rw [← hx]
  calc
    _ = q^(-2*s) * (2 * (∑' n : ℕ, ((n:ℝ)+1)^(-2*s))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp two_pos.le) (Real.rpow_nonneg hq.le _)

private theorem digit_sum_lower {q s : ℝ} (hq : 0 < q) (hs : 1/2 < s) :
    q^(-2*s) * (s-1/2)⁻¹ ≤ (∑' d, scaledDigitWeight q s d) := by
  rw [scaledDigitWeight_tsum hq hs]
  have hp := (pseries_integral_bounds hs).1
  have hx : ((s-1/2)⁻¹ : ℝ) = 2*(1/(2*s-1)) := by
    rw [one_div (2*s-1),show 2*s-1 = 2*(s-1/2) by ring,mul_inv]
    ring
  rw [hx]
  calc
    _ ≤ q^(-2*s) * (2 * (∑' n : ℕ, ((n:ℝ)+1)^(-2*s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp two_pos.le) (Real.rpow_nonneg hq.le _)
    _ = _ := by ring

theorem hecke_convergence_nonempty {w : ℝ} (hw : 2 ≤ w) :
    ∃ s : ℝ, 0 ≤ s ∧ PoincareConverges w s := by
  rcases hw.eq_or_lt with rfl|hw'
  · exact ⟨2,by norm_num,width_two_poincare_converges (by norm_num)⟩
  let q := w-1
  have hq : 1 < q := by dsimp [q]; linarith
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hLog : 0 < Real.log q := Real.log_pos hq
  let s := 1 + Real.log 5 / (2*Real.log q)
  have hs : 1 < s := lt_add_of_pos_right _ (div_pos (Real.log_pos (by norm_num)) (by positivity))
  have hEx : q^(-2*s) ≤ (1:ℝ)/5 := by
    rw [Real.rpow_def_of_pos hq₀,
      show (1:ℝ)/5=Real.exp (-Real.log 5) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num]
    apply Real.exp_le_exp.mpr
    have he : Real.log q * (-2*s) = -2*Real.log q-Real.log 5 := by
      dsimp [s]
      field_simp [hLog.ne']; ring
    linarith
  have hInv : (s-1/2)⁻¹ ≤ 2 := by
    have hs' : (1:ℝ)/2 ≤ s-1/2 := by linarith
    have h := inv_anti₀ (by norm_num : 0 < (1:ℝ)/2) hs'
    norm_num at h ⊢
    exact h
  refine ⟨s,by linarith,conePoincare_converges_of_digit_tsum_lt_one hw (by linarith) ?_⟩
  change (∑' d, scaledDigitWeight q s d) < 1
  have hUp := digit_sum_upper hq₀ (show 1/2<s by linarith)
  have hP := mul_le_mul hEx (show 2+(s-1/2)⁻¹ ≤ 4 by linarith)
    (add_nonneg (by norm_num) (inv_nonneg.mpr (show 0 ≤ s-1/2 by linarith))) (by norm_num : 0 ≤ (1:ℝ)/5)
  exact hUp.trans_lt (hP.trans_lt (by norm_num))

theorem hecke_exponent_explicit_lower {w : ℝ} (hw : 2 ≤ w) :
    1/2+(w+1+2*Real.log (w+1))⁻¹ ≤ heckeExponent w := by
  let q := w+1
  have hq : 1 < q := by dsimp [q]; linarith
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hLog := Real.log_pos hq
  let a := (q+2*Real.log q)⁻¹
  have hDen : 0 < q+2*Real.log q := by positivity
  have ha : 0 < a := inv_pos.mpr hDen
  let s := (1:ℝ)/2+a
  have hs : 1/2 < s := lt_add_of_pos_right _ ha
  have he : q^(-2*s) = q⁻¹ * Real.exp (-2*a*Real.log q) := by
    rw [Real.rpow_def_of_pos hq₀]
    have h : Real.log q * (-2*s) = -Real.log q + (-2*a*Real.log q) := by dsimp [s]; ring
    rw [h,Real.exp_add,Real.exp_neg,Real.exp_log hq₀]
  have hA : 1 - 2*a*Real.log q = q*a := by
    dsimp [a]
    field_simp [hDen.ne']; ring
  have hE : q*a ≤ Real.exp (-2*a*Real.log q) := by
    have hp := Real.add_one_le_exp (-2*a*Real.log q)
    linarith
  have hGe : 1 ≤ q^(-2*s) * (s-1/2)⁻¹ := by
    rw [he,show s-1/2=a by dsimp [s]; ring]
    have hk := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hq₀.le)) (inv_nonneg.mpr ha.le)
    rw [← mul_assoc q⁻¹ q a,inv_mul_cancel₀ hq₀.ne',one_mul,mul_inv_cancel₀ ha.ne'] at hk
    exact hk
  have hn := conePoincare_not_converges_of_digit_tsum_ge_one hw hs (hGe.trans (digit_sum_lower hq₀ hs))
  exact heckeExponent_ge_of_not_converges (hecke_convergence_nonempty hw) hn

theorem hecke_exponent_gt_half {w : ℝ} (hw : 2 ≤ w) : 1/2 < heckeExponent w := by
  have hlog := Real.log_nonneg (show 1 ≤ w+1 by linarith)
  exact (lt_add_of_pos_right _ (inv_pos.mpr (by linarith : 0 < w+1+2*Real.log (w+1)))).trans_le
    (hecke_exponent_explicit_lower hw)

theorem hecke_exponent_explicit_upper {w : ℝ} (hw : 4 < w) :
    heckeExponent w ≤ 1/2+(w-4)⁻¹ := by
  let q := w-1
  have hq : 3 < q := by dsimp [q]; linarith
  let a := (q-3)⁻¹
  let s := 1/2+a
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have hs : 1/2 < s := lt_add_of_pos_right _ ha
  have he : q^(-2*s) ≤ q⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hq₀ : 0 < q := by linarith
  have hh : q⁻¹ * (2+(s-1/2)⁻¹) = 1-q⁻¹ := by
    rw [show s-1/2=a by dsimp [s]; ring]
    dsimp [a]
    rw [inv_inv]
    field_simp
    ring
  have hu := digit_sum_upper hq₀ hs
  have hb : (∑' d, scaledDigitWeight q s d) < 1 := by
    calc
      _ ≤ q^(-2*s) * (2+(s-1/2)⁻¹) := hu
      _ ≤ q⁻¹ * (2+(s-1/2)⁻¹) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = 1-q⁻¹ := hh
      _ < 1 := sub_lt_self _ (inv_pos.mpr hq₀)
  have hX := heckeExponent_le_of_converges (show 0 ≤ s by linarith)
    (conePoincare_converges_of_digit_tsum_lt_one (show 2 ≤ w by linarith) hs hb)
  convert hX using 1
  dsimp [s,a,q]
  congr 2
  ring

#print axioms hecke_convergence_nonempty
#print axioms hecke_exponent_explicit_lower
#print axioms hecke_exponent_explicit_upper

end WP.V5.Spectral.HeckePoincareProof
