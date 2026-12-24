import Mathlib

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CollarInflation
open Set MeasureTheory
open scoped _root_.Topology

/-- An explicit genuine C-infinity majorizing interpolation for the
ORIGINAL appK inflation profile, equal2 below1 and equalu above3. -/
def cutoff (u:ℝ):ℝ:=Real.smoothTransition ((u-1)/2)

def profile (u:ℝ):ℝ:=2+u*cutoff u-2*(cutoff u)^2

lemma cutoff_half : cutoff 2=1/2 := by
  unfold cutoff Real.smoothTransition
  norm_num
  have hp:0<expNegInvGlue (1/2):=expNegInvGlue.pos_of_pos (by norm_num)
  field_simp
  norm_num

lemma cutoff_nonneg (u:ℝ):0≤cutoff u:=Real.smoothTransition.nonneg _
lemma cutoff_le_one (u:ℝ):cutoff u≤1:=Real.smoothTransition.le_one _
lemma cutoff_monotone : Monotone cutoff := by
  intro u v huv
  apply Real.smoothTransition.monotone
  linarith

lemma profile_smooth : ContDiff ℝ (⊤:ℕ∞) profile := by
  have hc:ContDiff ℝ (⊤:ℕ∞) cutoff:=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)
  exact (contDiff_const.add (contDiff_id.mul hc)).sub (contDiff_const.mul (hc.pow 2))

lemma profile_eq_two (u:ℝ)(hu:u≤1):profile u=2 := by
  have hc:cutoff u=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [profile,hc,mul_zero,zero_pow two_ne_zero,sub_zero,add_zero]

lemma profile_eq_self (u:ℝ)(hu:3≤u):profile u=u := by
  have hc:cutoff u=1:=Real.smoothTransition.one_of_one_le (by linarith)
  simp only [profile,hc,mul_one,one_pow]
  ring

lemma profile_ge_two_and_self (u:ℝ):2≤profile u ∧ u≤profile u := by
  by_cases hlow:u≤1
  · rw [profile_eq_two u hlow]
    exact ⟨le_rfl,by linarith⟩
  by_cases hhigh:3≤u
  · rw [profile_eq_self u hhigh]
    exact ⟨by linarith,le_rfl⟩
  have hu1:1≤u:=le_of_lt (lt_of_not_ge hlow)
  have hu3:u≤3:=le_of_lt (lt_of_not_ge hhigh)
  have hc0:=cutoff_nonneg u
  have hc1:=cutoff_le_one u
  by_cases hu2:u≤2
  · have hch:cutoff u≤1/2:=by simpa only [cutoff_half] using cutoff_monotone hu2
    have hp:0≤cutoff u*(u-2*cutoff u):=mul_nonneg hc0 (by linarith)
    have hh:2≤profile u:=by dsimp only [profile];nlinarith only [hp]
    exact ⟨hh,hu2.trans hh⟩
  · have hch:1/2≤cutoff u:=by simpa only [cutoff_half] using cutoff_monotone (le_of_lt (lt_of_not_ge hu2))
    have hp:0≤(1-cutoff u)*(2+2*cutoff u-u):=mul_nonneg (by linarith) (by linarith)
    have hh:u≤profile u:=by dsimp only [profile];nlinarith only [hp]
    exact ⟨(le_of_lt (lt_of_not_ge hu2)).trans hh,hh⟩

lemma profile_upper (u:ℝ):profile u≤ max 5 u := by
  by_cases hu:3≤u
  · rw [profile_eq_self u hu];exact le_max_right _ _
  apply le_trans _ (le_max_left _ _)
  have hc0:=cutoff_nonneg u
  have hc1:=cutoff_le_one u
  have hu3:u≤3:=le_of_lt (lt_of_not_ge hu)
  have hp:=mul_le_mul_of_nonneg_right hu3 hc0
  dsimp only [profile]
  nlinarith [sq_nonneg (cutoff u)]

end WP.V5.Spectral.CollarInflation
