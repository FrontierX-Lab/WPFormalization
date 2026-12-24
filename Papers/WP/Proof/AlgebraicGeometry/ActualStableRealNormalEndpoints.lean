import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalAdjacency

/-! The full normal return gap is an actual open interval in physical arclength. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

variable {A : SL(2, ℝ)} {x : ℝ}

theorem direct_iff (h : aligned A) (s : ℝ) :
    direct A s ↔ polynomial A⁻¹ (Real.exp s) < 0 := by
  have he : polynomial A⁻¹ (Real.exp s) = -(Real.exp s * (ldiff A s * rdiff A s)) := by
    norm_num [polynomial, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ldiff, rdiff]
    field_simp
    ring
  rw [he, neg_lt_zero, mul_pos_iff_of_pos_left (Real.exp_pos _), mul_pos_iff]
  refine ⟨fun h' => Or.inr h', ?_⟩
  rintro (⟨hl, hr⟩ | h')
  · obtain ⟨ha, _, hc, hd⟩ := h
    have hx := mul_lt_mul_of_pos_right (sub_pos.mp hr) (mul_pos hc (Real.exp_pos s))
    have hy := mul_lt_mul_of_pos_left (sub_pos.mp hl) (neg_pos.mpr hd)
    linarith [scaled_det A s]
  exact h'

theorem upper_iff {B : SL(2, ℝ)} (h : aligned B) (s : ℝ)
    (hB : -tau B = rate B + (rate B)⁻¹) :
    rdiff B s < rate B ↔ B 1 0 * Real.exp s < B 0 0 + rate B := by
  obtain ⟨ha, _, hc, hd⟩ := h
  have hi := rate_pos B
  unfold tau at hB
  have hd' : 0 < -B 1 1 - rate B := by linarith [inv_pos.mpr hi]
  have he : (-B 1 1 - rate B) * (B 0 0 + rate B) = 1 + B 0 0 * -B 1 1 := by
    linear_combination rate B * hB + mul_inv_cancel₀ hi.ne'
  rw [rdiff, sub_lt_comm, ← mul_lt_mul_iff_left₀ (mul_pos hc (Real.exp_pos s)),
    scaled_det, ← he, mul_lt_mul_iff_right₀ hd']

def leftTip (A : SL(2, ℝ)) := Real.log ((A 0 0 - rate A) / A 1 0)
def rightTip (A : SL(2, ℝ)) (x : ℝ) :=
  Real.log ((A 0 0 + Real.exp (x / 2) * rate (slide A (-x))) / A 1 0)

theorem left_pos (H : neighbors A x) : 0 < A 0 0 - rate A ∧ 0 < A 0 0 - (rate A)⁻¹ := by
  have h := H.left_spec.2
  unfold tau at h
  constructor <;> linarith [H.signs.2.2.2, rate_pos A, inv_pos.mpr (rate_pos A)]

theorem visible_interval (H : neighbors A x) :
    {s | visible A x s} = Ioo (leftTip A) (rightTip A x) := by
  obtain ⟨ha, _, hc, _⟩ := H.signs
  obtain ⟨e, _, f, _⟩ := slide_entries A (-x)
  have hp := rate_pos (slide A (-x))
  ext s
  rw [mem_ofPred_eq, mem_Ioo, visible_iff H, ldiff,
    upper_iff (slide_aligned H.signs _) s H.right_spec.2, e, f,
    leftTip, rightTip, Real.log_lt_iff_lt_exp (div_pos (left_pos H).1 hc),
    Real.lt_log_iff_exp_lt (by positivity), div_lt_iff₀ hc, lt_div_iff₀ hc,
    neg_div, Real.exp_neg]
  have hq := Real.exp_pos (x / 2)
  constructor
  · rintro ⟨h, h'⟩
    field_simp at h'
    constructor <;> linarith
  rintro ⟨h, h'⟩
  constructor
  · linarith
  field_simp
  linarith

end WP.Geometry.HyperbolicGaps.Normal
