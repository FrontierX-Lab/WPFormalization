import Papers.WP.Proof.Analysis.Painleve.DetourArcGeometry

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set

theorem rightPoint_of_gap_ge {c r d : ℝ} (hr : 0<r) (hd : 2*r≤d) :
    rightPoint c r d=(c+r : ℝ) := by
  rw [rightPoint,cutAngle_eq_zero hr hd]
  simp [circleMap]

theorem leftPoint_of_gap_ge {c r d : ℝ} (hr : 0<r) (hd : 2*r≤d) :
    leftPoint c r d=(c-r : ℝ) := by
  rw [leftPoint,cutAngle_eq_zero hr hd]
  simp [circleMap,sub_eq_add_neg]

/-- The actual connector is a real line in the separated case and a zero-angle
arc on the preceding circle in the overlap case. The latter is not mislabeled
as a real line when its constant point has positive imaginary part. -/
def connector (c r d : ℝ) : Piece :=
  if 2*r≤d then .line (c+r : ℝ) (c+d-r : ℝ)
  else .arc c r (cutAngle r d) (cutAngle r d)

theorem connector_zero {c r d : ℝ} (hr : 0<r) :
    (connector c r d).eval 0=rightPoint c r d := by
  by_cases h : 2*r≤d
  · rw [connector,ite_eq_left h,line_zero,rightPoint_of_gap_ge hr h]
  · simp only [connector,ite_eq_right h,arc_zero,rightPoint]

theorem connector_one {c r d : ℝ} (hr : 0<r) (hd : 0≤d) :
    (connector c r d).eval 1=leftPoint (c+d) r d := by
  by_cases h : 2*r≤d
  · rw [connector,ite_eq_left h,line_one,leftPoint_of_gap_ge hr h]
  · have he := gap_difference (c := c) hr hd
    rw [max_eq_left (by linarith : d-2*r≤0)] at he
    have heq : leftPoint (c+d) r d=rightPoint c r d := by exact sub_eq_zero.mp he
    rw [connector,ite_eq_right h,arc_one,heq]
    rfl

theorem connector_cost (c r d : ℝ) :
    (connector c r d).cost=max 0 (d-2*r) := by
  by_cases h : 2*r≤d
  · rw [connector,ite_eq_left h]
    change ‖((c+d-r : ℝ) : ℂ)-((c+r : ℝ) : ℂ)‖=max 0 (d-2*r)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have he : c+d-r-(c+r)=d-2*r := by ring
    rw [he,abs_of_nonneg (by linarith),max_eq_right (by linarith)]
  · simp only [connector,ite_eq_right h,Piece.cost,sub_self,abs_zero,mul_zero,
      max_eq_left (show d-2*r≤0 by linarith)]

theorem connector_overlap_eval {c r d : ℝ} (h : d<2*r) (t : ℝ) :
    (connector c r d).eval t=rightPoint c r d := by
  simp only [connector,ite_eq_right (not_le.mpr h),Piece.eval,sub_self,mul_zero,add_zero,rightPoint]

/-- Actual real-line evaluation and bounds used for every non-circular gap. -/
theorem real_line_eval (a b t : ℝ) :
    (Piece.line (a : ℂ) (b : ℂ)).eval t=(a+t*(b-a) : ℝ) := by
  simp only [Piece.eval,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]

theorem real_line_parameter_bounds {a b t : ℝ} (hab : a≤b) (ht : t∈Icc (0 : ℝ) 1) :
    a≤a+t*(b-a) ∧ a+t*(b-a)≤b := by
  constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]

end WP.Analysis.HuYanDetour
