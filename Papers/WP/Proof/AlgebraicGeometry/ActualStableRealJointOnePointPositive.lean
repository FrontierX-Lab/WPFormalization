import Papers.WP.Proof.Marked.Positivity
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointGenusTwo

/-! Strict positivity of each entry on the given one-point realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

universe u

def degreeAt {g : ℕ} (D : DMClasses.{u} g 1) (k : ℕ) : ℝ :=
  D.integral (D.kappa₁ ^ (dimension g 1 - k) * D.psi 0 ^ k)

theorem degreeAt_pos {P : PsiTheory} (R : IntersectionRealization.{u} P)
    {g k : ℕ} (hg : 1 ≤ g) (hk : k ≤ dimension g 1) : 0 < degreeAt (R.classes g 1) k := by
  have hs : Stable g 1 := by unfold Stable; omega
  have hn := normalized_pos_valid_nonempty P g [k] (by simp)
    (by simpa using hs) (by simpa using hk) 0 ⟨le_rfl, y₀_pos.le⟩
  rw [normalized, ite_eq_right y₀_pos.ne] at hn
  have hr := r_pos 0 ⟨le_rfl, y₀_pos⟩
  rw [a_zero] at hn
  have hu : 0 < shifted P g [k] 0 := pos_of_mul_pos_right hn (by positivity)
  have hm : 0 < mixedBracket P g [k] := by unfold mixedBracket; positivity
  have he := WP.Geometry.geometricBracket_eq_model P R g 1 (fun _ => k)
    hs (by simpa only [Fin.sum_univ_one] using hk)
  have hb : 0 < (oddFactorial k : ℝ) * 4^k * (2*Real.pi^2)^(dimension g 1 - k) *
      (degreeAt (R.classes g 1) k / ((dimension g 1 - k).factorial : ℝ)) := by
    have hp : 0 < geometricBracket (R.classes g 1) (fun _ => k) := by
      rw [he]
      simpa only [List.ofFn_const, List.replicate_succ, List.replicate_zero] using hm
    simpa only [geometricBracket, Fin.sum_univ_one, Fin.prod_univ_one, mixedIntegral,
      degreeAt, hs, hk, and_self, ite_true] using hp
  exact (div_pos_iff_of_pos_right (by positivity)).mp (pos_of_mul_pos_right hb (by positivity))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
