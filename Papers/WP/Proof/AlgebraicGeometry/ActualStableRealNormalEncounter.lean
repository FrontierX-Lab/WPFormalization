import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCrossing

/-! A transverse encounter is detected by two real ratios. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar

def relation (p r d l t v : ℝ) : Prop :=
  Real.exp (-v) * (p + r) = Real.exp (-t) * (p - r) ∧
  Real.exp (-v) * Real.exp (-t) * (l + d) = l - d

def encounter (p r d l : ℝ) : Prop :=
  ∃ t v : ℝ, 0 ≤ t ∧ t < v ∧ relation p r d l t v

theorem encounter_flip (p r d l : ℝ) :
    encounter (-p) (-r) d l ↔ encounter p r d l := by
  have h (t v : ℝ) : relation (-p) (-r) d l t v ↔ relation p r d l t v := by
    simp only [relation, ← neg_add, ← neg_sub', mul_neg, neg_inj]
  simp only [encounter, h]

private theorem sign_test {p r u v : ℝ} (hv : 0 < v) (hu : v < u)
    (hr : r < p) (e : v * (p + r) = u * (p - r)) : 0 < r := by
  apply pos_of_mul_pos_left _ hv.le
  linarith only [e, mul_pos (sub_pos.mpr hu) (sub_pos.mpr hr)]

theorem encounter_bounds {p r d l : ℝ} (h : encounter p r d l)
    (hr : r < p) (hd : 0 < d) (hl : 0 < l) : 0 < r ∧ d < l := by
  obtain ⟨t, v, _, htv, e, e'⟩ := h
  refine ⟨sign_test (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_lt_neg htv)) hr e, ?_⟩
  apply sub_pos.mp
  rw [← e']
  positivity

theorem solve_encounter {p r d l : ℝ} (hr : r < p) (hr' : 0 < r)
    (hd : 0 < d) (hl : d < l) (hpp : r * l < p * d) :
    ∃ t v : ℝ, 0 < t ∧ t < v ∧ relation p r d l t v := by
  have hp := hr'.trans hr
  have hl' := hd.trans hl
  let u := (p - r) / (p + r)
  let w := (l - d) / (l + d)
  have hu : 0 < u := div_pos (sub_pos.mpr hr) (by positivity)
  have hw : 0 < w := div_pos (sub_pos.mpr hl) (by positivity)
  have hi : u < 1 := (div_lt_one (by positivity : 0 < p + r)).mpr (by linarith)
  have hj : w < u := by
    unfold w u
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let z := Real.sqrt (w / u)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := by
    have h₀ : z ^ 2 = w / u := Real.sq_sqrt (by positivity)
    nlinarith [(div_lt_one hu).mpr hj]
  refine ⟨-Real.log z, -Real.log (z * u), neg_pos.mpr (Real.log_neg hz hz'),
    neg_lt_neg (Real.log_lt_log (by positivity) (mul_lt_of_lt_one_right hz hi)), ?_⟩
  rw [relation, neg_neg, neg_neg, Real.exp_log hz, Real.exp_log (by positivity)]
  constructor
  · rw [mul_assoc, show u * (p + r) = p - r from div_mul_cancel₀ _ (by positivity)]
  rw [mul_right_comm z u z, ← sq, show z ^ 2 = w / u from Real.sq_sqrt (by positivity),
    div_mul_cancel₀ _ hu.ne']
  exact div_mul_cancel₀ _ (by positivity)

end WP.Geometry.HyperbolicGaps.Normal
