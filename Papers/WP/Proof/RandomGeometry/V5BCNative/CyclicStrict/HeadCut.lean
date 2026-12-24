import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.SwingAdmissibility
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions

/-! The exact lambda-quadratic cut test at the incoming side is the ordinary
opposite-angle nonobtuse condition. This is proved from the literal sine
ratios, not an independently supplied geometric compatibility field. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem headNonobtuse_incoming_iff (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle) :
    headNonobtuse ab 0 ↔ Real.pi/2 ≤ ab.1+ab.2 := by
  rcases hab with ⟨ha,hb,hS⟩
  have hsa : 0 < Real.sin ab.1 := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin ab.2 := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hss : 0 < Real.sin (ab.1+ab.2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hS
  have hq : (Real.sin ab.1 / Real.sin (ab.1+ab.2))^2 +
      (Real.sin ab.2 / Real.sin (ab.1+ab.2))^2 - 1 =
      (-2 * Real.sin ab.1 * Real.sin ab.2 * Real.cos (ab.1+ab.2)) /
        Real.sin (ab.1+ab.2)^2 := by
    field_simp
    nlinarith [sin_sum_cosine_law ab.1 ab.2]
  change (0 ≤ (Real.sin ab.1 / Real.sin (ab.1+ab.2))^2 +
    (Real.sin ab.2 / Real.sin (ab.1+ab.2))^2 - (1:ℝ)^2) ↔ _
  norm_num only [one_pow]
  rw [hq,le_div_iff₀ (sq_pos_of_pos hss),zero_mul]
  have hprod : 0 < 2 * Real.sin ab.1 * Real.sin ab.2 := by positivity
  have hcos : (0 ≤ -2 * Real.sin ab.1 * Real.sin ab.2 * Real.cos (ab.1+ab.2)) ↔
      Real.cos (ab.1+ab.2) ≤ 0 := by
    constructor <;> intro h <;> nlinarith
  rw [hcos,← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨by linarith,le_of_lt hS⟩
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem headNonobtuse_rootOpposite_iff (l r : Shape) (x : Coordinates (.node () l r))
    (h : StrictAdmissible 0 (.node () l r) x) :
    headNonobtuse (firstAngles l r x) 0 ↔ rootOpposite (.node () l r) x ≤ Real.pi/2 := by
  have hpos : firstAngles l r x ∈ positiveAngleTriangle :=
    ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩
  rw [headNonobtuse_incoming_iff _ hpos]
  dsimp [rootOpposite]
  constructor <;> intro h <;> linarith

end WP.V5.Brownian.BC.CyclicReroot
