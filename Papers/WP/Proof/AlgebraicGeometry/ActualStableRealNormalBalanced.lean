import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMarkedIdentity

/-! The central ray in the direct shadow avoids all returns to its own target. -/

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
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


def balanced (A : SL(2, ℝ)) (s : ℝ) : Prop :=
  ∃ u : ℝ, 1 < u ∧ A 1 0 * Real.exp s = u * A 0 0 ∧
    A 0 1 / Real.exp s = u * A 1 1

theorem exists_balanced {A : SL(2, ℝ)} (ha : aligned A) : ∃ s, balanced A s := by
  obtain ⟨ha,hb,hc,hd⟩ := ha
  let y := A 0 0 * -A 1 1
  have hy : 0 < y := mul_pos ha (neg_pos.mpr hd)
  let u := Real.sqrt ((1 + y) / y)
  have hu : u ^ 2 = (1 + y) / y := Real.sq_sqrt (by positivity)
  have he : 1 < u := by
    have hp : 1 < (1 + y) / y := (one_lt_div hy).mpr (by linarith)
    nlinarith [Real.sqrt_nonneg ((1 + y) / y)]
  let s := Real.log (u * A 0 0 / A 1 0)
  have hh : A 1 0 * Real.exp s = u * A 0 0 := by
    rw [show Real.exp s = _ from Real.exp_log
      (div_pos (mul_pos (zero_lt_one.trans he) ha) hc)]
    field_simp
  refine ⟨s, u, he, hh, ?_⟩
  have hf := scaled_det A s
  rw [hh, neg_div, neg_mul] at hf
  apply mul_right_cancel₀ (mul_pos (zero_lt_one.trans he) ha).ne'
  rw [neg_eq_iff_eq_neg.mp hf]
  have hi : u ^ 2 * (A 0 0 * -A 1 1) = 1 + y := (eq_div_iff hy.ne').mp hu
  unfold y at hi
  linarith only [hi]

theorem balanced.direct_ray {A : SL(2, ℝ)} {s : ℝ} (h : balanced A s) (ha : aligned A) :
    direct A s := by
  obtain ⟨u, hu, hl, hr⟩ := h
  rw [direct, ldiff, rdiff, hl, neg_div, hr]
  constructor
  · nlinarith [ha.1]
  nlinarith [ha.2.2.2]

theorem balanced.slides {A : SL(2, ℝ)} {s : ℝ} (h : balanced A s) (r : ℝ) :
    balanced (slide A r) s := by
  obtain ⟨u, hu, hl, hr⟩ := h
  obtain ⟨a,b,c,d⟩ := slide_entries A r
  refine ⟨u, hu, ?_, ?_⟩
  · rw [c, a, mul_right_comm, hl, mul_assoc]
  rw [b, d, div_right_comm, hr, mul_div_assoc]

theorem balanced.no_return {A : SL(2, ℝ)} {s : ℝ} (h : balanced A s)
    (ht : tau A ≠ 0) : ¬ returns A s := by
  obtain ⟨u, hu, hl, hr⟩ := h
  rintro ⟨t,v,_,_,he⟩
  have hf := ((crossing_iff A s t v).mp he).1
  have hb : bias A s = u * tau A := by rw [bias, hl, hr, ← mul_add]; rfl
  rw [hb, ← one_add_mul, ← one_sub_mul, ← mul_assoc, ← mul_assoc,
    mul_left_inj' ht] at hf
  exact (mul_pos (Real.exp_pos (-v)) (show 0 < 1 + u by linarith)).not_ge
    (hf.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hu))).le

end WP.Geometry.HyperbolicGaps.Normal
