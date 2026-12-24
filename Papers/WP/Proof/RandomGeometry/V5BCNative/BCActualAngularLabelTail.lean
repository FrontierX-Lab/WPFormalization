import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.AngleSpine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A large genuine log-sine increment lies in one of the four small-angle
strips of the original angular triangle. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.Common

private theorem near_endpoint_of_sin_lt (x ε : ℝ) (hx : 0 ≤ x) (hxπ : x ≤ Real.pi)
    (h : Real.sin x < ε) : x < (Real.pi / 2) * ε ∨ Real.pi - x < (Real.pi / 2) * ε := by
  have hp : 0 < Real.pi / 2 := by positivity
  by_cases hmid : x ≤ Real.pi / 2
  · left
    have hh := (Real.mul_le_sin hx hmid).trans_lt h
    rw [mul_comm (Real.pi / 2) ε]
    apply (div_lt_iff₀ hp).mp
    have he : x / (Real.pi / 2) = 2 / Real.pi * x := by
      field_simp
    rwa [he]
  · right
    have hy : 0 ≤ Real.pi - x := sub_nonneg.mpr hxπ
    have hy' : Real.pi - x ≤ Real.pi / 2 := by linarith
    have hh := (Real.mul_le_sin hy hy').trans_lt
      (by rwa [Real.sin_pi_sub] : Real.sin (Real.pi - x) < ε)
    rw [mul_comm (Real.pi / 2) ε]
    apply (div_lt_iff₀ hp).mp
    have he : (Real.pi - x) / (Real.pi / 2) = 2 / Real.pi * (Real.pi - x) := by
      field_simp
    rwa [he]

private theorem sin_or_sin_of_logRatio_large (x y u : ℝ) (hx : 0 < x) (hxπ : x < Real.pi)
    (hy : 0 < y) (hyπ : y < Real.pi)
    (h : u < |2 * Real.log (Real.sin x / Real.sin y)|) :
    Real.sin x < Real.exp (-u / 2) ∨ Real.sin y < Real.exp (-u / 2) := by
  by_contra! hn
  have hx' := Real.sin_pos_of_pos_of_lt_pi hx hxπ
  have hy' := Real.sin_pos_of_pos_of_lt_pi hy hyπ
  have hxl := Real.log_le_log (Real.exp_pos _) hn.1
  have hyl := Real.log_le_log (Real.exp_pos _) hn.2
  rw [Real.log_exp] at hxl hyl
  have hxu := Real.log_nonpos hx'.le (Real.sin_le_one x)
  have hyu := Real.log_nonpos hy'.le (Real.sin_le_one y)
  have hle : |2 * Real.log (Real.sin x / Real.sin y)| ≤ u := by
    rw [Real.log_div hx'.ne' hy'.ne', abs_le]
    constructor <;> linarith
  exact (not_lt_of_ge hle) h

/-- The elementary strips behind the uniform angular increment tail apply
to either outgoing side in the exact signed-label convention. -/
theorem angularLabelIncrement_abs_large (b : Bool) (a c u : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htri : a + c < Real.pi)
    (h : u < |if b then rightLabelIncrement a c else leftLabelIncrement a c|) :
    let ε := (Real.pi / 2) * Real.exp (-u / 2)
    let x := if b then c else a
    (x < ε ∨ Real.pi - x < ε) ∨ (a + c < ε ∨ Real.pi - (a + c) < ε) := by
  dsimp only
  let x := if b then c else a
  have hx : 0 < x := by cases b <;> assumption
  have hxπ : x < Real.pi := by
    cases b
    · change a < Real.pi
      linarith
    · change c < Real.pi
      linarith
  have hEq : (if b then rightLabelIncrement a c else leftLabelIncrement a c) =
      2 * Real.log (Real.sin x / Real.sin (a + c)) := by
    cases b <;> rfl
  rw [hEq] at h
  rcases sin_or_sin_of_logRatio_large x (a + c) u hx hxπ (by linarith) htri h with hs | hs
  · exact Or.inl (near_endpoint_of_sin_lt _ _ hx.le hxπ.le hs)
  · exact Or.inr (near_endpoint_of_sin_lt _ _ (by positivity) htri.le hs)

/-- A large physical label increment forces one of the three original
cubic angles below the exponential threshold. -/
theorem angularLabelIncrement_abs_large_cubic (b : Bool) (a c u : ℝ)
    (ha : 0 < a) (hc : 0 < c) (htri : a + c < Real.pi)
    (h : u < |if b then rightLabelIncrement a c else leftLabelIncrement a c|) :
    let ε := (Real.pi / 2) * Real.exp (-u / 2)
    a ≤ ε ∨ c ≤ ε ∨ Real.pi - (a + c) ≤ ε := by
  dsimp only
  let ε := (Real.pi / 2) * Real.exp (-u / 2)
  change a ≤ ε ∨ c ≤ ε ∨ Real.pi - (a + c) ≤ ε
  have h' := angularLabelIncrement_abs_large b a c u ha hc htri h
  change ((if b then c else a) < ε ∨ Real.pi - (if b then c else a) < ε) ∨
    (a + c < ε ∨ Real.pi - (a + c) < ε) at h'
  rcases h' with (hh | hh) | (hh | hh)
  · cases b
    · exact Or.inl (le_of_lt hh)
    · exact Or.inr (Or.inl (le_of_lt hh))
  · right
    right
    cases b
    · change Real.pi - a < ε at hh
      linarith
    · change Real.pi - c < ε at hh
      linarith
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr hh.le)

end WP.V5.Brownian.BC.Common
