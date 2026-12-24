import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangTestSpace
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects
import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Nonnegative

/-! Literal positive/negative tests and finite AH linearity. No WP integral,
normalized average, source-family law or quantitative conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v
namespace WP.V5.HuangLinearity
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open scoped Classical BigOperators

/-- Positive part has the SAME original support and amplitude constants. -/
theorem huangTest_pos_part {f:ℝ→ℝ} {T B:ℝ} (hf:HuangTest f T B) :
    HuangTest (fun x=>max (f x) 0) T B :=by
  obtain ⟨hT,hB,hm,he,hb,hs⟩:=hf
  refine ⟨hT,hB,hm.max measurable_const,?_,?_,?_⟩
  · intro x
    dsimp only
    rw [he x]
  · intro x
    rw [abs_of_nonneg (le_max_right (f x) 0)]
    exact max_le ((le_abs_self _).trans (hb x)) hB
  · intro x hx
    dsimp only
    rw [hs x hx,max_self]

/-- Negative part also preserves the original constants, without requiring
smoothness of max at a zero of f. HuangTest is the exact bounded Borel class. -/
theorem huangTest_neg_part {f:ℝ→ℝ} {T B:ℝ} (hf:HuangTest f T B) :
    HuangTest (fun x=>max (-f x) 0) T B :=by
  obtain ⟨hT,hB,hm,he,hb,hs⟩:=hf
  refine ⟨hT,hB,hm.neg.max measurable_const,?_,?_,?_⟩
  · intro x
    dsimp only
    rw [he x]
  · intro x
    rw [abs_of_nonneg (le_max_right (-f x) 0)]
    apply max_le _ hB
    have h: -f x≤|-f x|:=le_abs_self _
    exact h.trans (by simpa only [abs_neg] using hb x)
  · intro x hx
    dsimp only
    rw [hs x hx,neg_zero,max_self]

/-- Absolute test keeps SAME T/B and all original even/Borel hypotheses. -/
theorem huangTest_abs {f:ℝ→ℝ} {T B:ℝ} (hf:HuangTest f T B) :
    HuangTest (fun x=>|f x|) T B :=by
  obtain ⟨hT,hB,hm,he,hb,hs⟩:=hf
  refine ⟨hT,hB,hm.abs,?_,?_,?_⟩
  · intro x
    dsimp only
    rw [he x]
  · intro x
    simpa only [abs_abs] using hb x
  · intro x hx
    dsimp only
    rw [hs x hx,abs_zero]

theorem test_eq_pos_sub_neg (f:ℝ→ℝ) :
    f=(fun x=>max (f x) 0)-(fun x=>max (-f x) 0) :=by
  funext x
  change f x=max (f x) 0-max (-f x) 0
  by_cases hx:0≤f x
  · simp only [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
  · have hn:f x≤0:=le_of_not_ge hx
    simp only [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_sub,neg_neg]

theorem abs_eq_pos_add_neg (f:ℝ→ℝ) :
    (fun x=>|f x|)=(fun x=>max (f x) 0)+(fun x=>max (-f x) 0) :=by
  funext x
  change |f x|=max (f x) 0+max (-f x) 0
  by_cases hx:0≤f x
  · simp only [abs_of_nonneg hx,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),add_zero]
  · have hn:f x≤0:=le_of_not_ge hx
    simp only [abs_of_nonpos hn,max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_add]

variable {h a k:ℕ} {x:Fin k→ℝ} (S:HuangBorderedSurface.{u,v} h a k x)

theorem fillingOrbital_zero (T:ℝ) : huangFillingOrbital S 0 T=0 :=by
  unfold huangFillingOrbital
  simp

theorem fillingOrbital_add (f g:ℝ→ℝ) (T:ℝ) :
    huangFillingOrbital S (f+g) T=huangFillingOrbital S f T+huangFillingOrbital S g T :=by
  unfold huangFillingOrbital
  simp only [Pi.add_apply,mul_add,add_div,Finset.sum_add_distrib]

theorem fillingOrbital_sub (f g:ℝ→ℝ) (T:ℝ) :
    huangFillingOrbital S (f-g) T=huangFillingOrbital S f T-huangFillingOrbital S g T :=by
  unfold huangFillingOrbital
  simp only [Pi.sub_apply,mul_sub,sub_div,Finset.sum_sub_distrib]

theorem fillingOrbital_smul (c:ℝ) (f:ℝ→ℝ) (T:ℝ) :
    huangFillingOrbital S (c • f) T=c*huangFillingOrbital S f T :=by
  unfold huangFillingOrbital
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro alpha _ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro nu _hn
  ring

theorem fillingOrbital_nonnegative (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) :
    0≤huangFillingOrbital S f T :=by
  exact WP.V5.OrbitalOrderedNN.literal_orbital_nonnegative S.model S.boundary f T hf

theorem fillingOrbital_pos_sub_neg (f:ℝ→ℝ) (T:ℝ) :
    huangFillingOrbital S f T=
      huangFillingOrbital S (fun x=>max (f x) 0) T-
        huangFillingOrbital S (fun x=>max (-f x) 0) T :=by
  rw [←fillingOrbital_sub,(test_eq_pos_sub_neg f).symm]

theorem fillingOrbital_abs_pos_add_neg (f:ℝ→ℝ) (T:ℝ) :
    huangFillingOrbital S (fun x=>|f x|) T=
      huangFillingOrbital S (fun x=>max (f x) 0) T+
        huangFillingOrbital S (fun x=>max (-f x) 0) T :=by
  rw [←fillingOrbital_add,(abs_eq_pos_add_neg f).symm]

end WP.V5.HuangLinearity
