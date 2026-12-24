import Papers.WP.Proof.Geometry.ComplexConeArguments

noncomputable section
open Set Real

namespace WP.Geometry.CircularSectors

/-- Exact principal argument of the actual quotient, including both ±2π corrections and
the endpoint convention (-π,π]. -/
theorem arg_div_principal_cut (x a : ℂ) (hx : x ≠ 0) (ha : a ≠ 0) :
    (x / a).arg = if π < x.arg - a.arg then x.arg - a.arg - 2 * π
      else if x.arg - a.arg ≤ -π then x.arg - a.arg + 2 * π else x.arg - a.arg := by
  have hang := congrArg Real.Angle.toReal (Complex.arg_div_coe_angle hx ha)
  rw [Complex.arg_coe_angle_toReal_eq_arg, ← Real.Angle.coe_sub] at hang
  rw [hang]
  have hlow : -2 * π < x.arg - a.arg := by
    linarith [Complex.neg_pi_lt_arg x, Complex.arg_le_pi a]
  have hhigh : x.arg - a.arg < 2 * π := by
    linarith [Complex.arg_le_pi x, Complex.neg_pi_lt_arg a]
  split_ifs with hup hdown
  · exact Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨hup, by linarith [Real.pi_pos]⟩
  · exact Real.Angle.toReal_coe_eq_self_add_two_pi_iff.mpr ⟨by linarith [Real.pi_pos], hdown⟩
  · exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩

/-- The proper circular interval in principal-argument coordinates: the closing interval
crossing the global cut is explicitly the union of its two tails. -/
def principalCircularInterval (a b : ℂ) : Set ℂ :=
  {x | if a.arg ≤ b.arg then a.arg ≤ x.arg ∧ x.arg ≤ b.arg
    else a.arg ≤ x.arg ∨ x.arg ≤ b.arg}

/-- The true quotient-sector equals the full cyclic principal interval, including a sector
crossing from the last sorted argument to the first.  Endpoint width <π is proved by hba. -/
theorem properSector_iff_principalCircularInterval (a b x : ℂ) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) (hba : 0 < (b / a).im) :
    x ∈ properCircularSector a b ↔ x ∈ principalCircularInterval a b := by
  have hblo : 0 < (b / a).arg := by
    have hn := Complex.arg_nonneg_iff.mpr hba.le
    have hne : (b / a).arg ≠ 0 := by
      intro hzero
      have hi := (Complex.arg_eq_zero_iff.mp hzero).2
      linarith
    exact lt_of_le_of_ne hn (Ne.symm hne)
  have hbhi : (b / a).arg < π := Complex.arg_lt_pi_iff.mpr (Or.inr hba.ne')
  have haL := Complex.neg_pi_lt_arg a
  have haH := Complex.arg_le_pi a
  have hbL := Complex.neg_pi_lt_arg b
  have hbH := Complex.arg_le_pi b
  have hxL := Complex.neg_pi_lt_arg x
  have hxH := Complex.arg_le_pi x
  rw [arg_div_principal_cut b a hb ha] at hblo hbhi
  change (0 ≤ (x / a).arg ∧ (x / a).arg ≤ (b / a).arg) ↔ _
  rw [arg_div_principal_cut x a hx ha, arg_div_principal_cut b a hb ha]
  change _ ↔ (if a.arg ≤ b.arg then a.arg ≤ x.arg ∧ x.arg ≤ b.arg
    else a.arg ≤ x.arg ∨ x.arg ≤ b.arg)
  split_ifs at hblo hbhi ⊢ <;> grind


end WP.Geometry.CircularSectors
