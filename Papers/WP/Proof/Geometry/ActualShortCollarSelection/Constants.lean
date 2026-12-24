import Papers.WP.Proof.Geometry.SmallDisplacementAlgebra
import Papers.WP.Proof.Geometry.StandardCollarAreaLower

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ShortCollarSelection
open Set
open WP.Geometry.HyperbolicMargulis

/-- A single concrete circumference scale, chosen inside the already
proved half-unit Margulis threshold. No surface-dependent choice occurs. -/
def collarB:ℝ:=Real.sinh (1/4)/12

def collarDelta:ℝ:=min (collarB/100) (1/4)

lemma collarB_positive:0<collarB:=by
  exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (by norm_num)
lemma collarDelta_positive:0<collarDelta:=lt_min (div_pos collarB_positive (by norm_num)) (by norm_num)
lemma collarDelta_lt_half:collarDelta<1/2:=by
  have h:=min_le_right (collarB/100) (1/4:ℝ)
  dsimp only [collarDelta]
  linarith
lemma collarDelta_lt_b:collarDelta<collarB:=by
  have h:=min_le_left (collarB/100) (1/4:ℝ)
  have hb:=collarB_positive
  dsimp only [collarDelta]
  linarith
lemma collar_buffer_small:6*collarB<Real.sinh (1/4):=by
  have hp:0<Real.sinh (1/4):=Real.sinh_pos_iff.mpr (by norm_num)
  unfold collarB
  linarith

/-- A true elementary estimate of the ORIGINAL hyperbolic function,
proved by the real mean-value theorem and the existing exact cosh bound. -/
lemma sinh_half_le_length {ell:ℝ} (hell:0<ell) (hsmall:ell≤1/2):
    Real.sinh (ell/2)≤ell:=by
  obtain ⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope Real.sinh Real.cosh (half_pos hell)
    Real.continuous_sinh.continuousOn (fun x _=>Real.hasDerivAt_sinh x)
  have hcosh:Real.cosh c≤Real.cosh (1/2):=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos hc.1,abs_of_pos (by norm_num:(0:ℝ)<1/2)];linarith [hc.2])
  have hc2:Real.cosh c≤2:=hcosh.trans (le_of_lt (cosh_half_lt.trans (by norm_num)))
  simp only [Real.sinh_zero,sub_zero] at he
  have hh:Real.sinh (ell/2)/(ell/2)≤2:=by rw [←he];exact hc2
  have hm:Real.sinh (ell/2)≤2*(ell/2):=(div_le_iff₀ (half_pos hell)).mp hh
  linarith

lemma collar_buffer_lt_one:6*collarB<1:=by
  have hh:=sinh_half_le_length (ell:=(1/2:ℝ)) (by norm_num) le_rfl
  have hh':Real.sinh (1/4)≤1/2:=by
    simpa only [show (1/2/2:ℝ)=1/4 by norm_num] using hh
  exact collar_buffer_small.trans (hh'.trans_lt (by norm_num))

end WP.V5.Spectral.ShortCollarSelection
