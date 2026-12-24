import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalContact

/-! A transverse return at positive times persists for nearby initial arclengths. -/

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

def ratioT (A : SL(2, ℝ)) (u : ℝ) := (tau A - bias A u) / (tau A + bias A u)
def productT (A : SL(2, ℝ)) (u : ℝ) :=
  (spanRaw A u - spanDiag A) / (spanRaw A u + spanDiag A)
def timeT (A : SL(2, ℝ)) (u : ℝ) := -(Real.log (productT A u / ratioT A u) / 2)
def timeV (A : SL(2, ℝ)) (u : ℝ) := timeT A u - Real.log (ratioT A u)

theorem solve_times (A : SL(2, ℝ)) (u : ℝ)
    (hr : 0 < ratioT A u) (hp : 0 < productT A u) :
    A • fermiPoint (timeT A u) u = fermiPoint (timeV A u) u := by
  have he : Real.exp (-timeV A u) = Real.exp (-timeT A u) * ratioT A u := by
    rw [timeV, sub_eq_add_neg, neg_add, neg_neg, Real.exp_add, Real.exp_log hr]
  have ht : Real.exp (-timeT A u) * Real.exp (-timeT A u) = productT A u / ratioT A u := by
    rw [← Real.exp_add, timeT, neg_neg, add_halves, Real.exp_log (div_pos hp hr)]
  have h₁ : tau A + bias A u ≠ 0 := by
    intro h
    simp [ratioT, h] at hr
  have h₂ : spanRaw A u + spanDiag A ≠ 0 := by
    intro h
    simp [productT, h] at hp
  rw [crossing_iff, he]
  constructor
  · rw [mul_assoc, ratioT, div_mul_cancel₀ _ h₁]
  rw [mul_right_comm (Real.exp _) (ratioT _ _), ht, div_mul_cancel₀ _ hr.ne',
    productT, div_mul_cancel₀ _ h₂]

theorem return_persists (A : SL(2, ℝ)) (s t v : ℝ) (hτ : tau A ≠ 0)
    (hd : spanDiag A ≠ 0) (ht : 0 < t) (htv : t < v)
    (h : A • fermiPoint t s = fermiPoint v s) (T : ℝ) (hT : v < T) :
    ∀ᶠ u in 𝓝 s, ∃ w < T, ∃ r : ℝ, 0 ≤ r ∧ r < w ∧ A • fermiPoint r u = fermiPoint w u := by
  obtain ⟨e, f⟩ := (crossing_iff A s t v).mp h
  have h₁ : tau A + bias A s ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at e
    have h' := (mul_eq_zero.mp e.symm).resolve_left (Real.exp_ne_zero _)
    exact hτ (by linarith)
  have h₂ : spanRaw A s + spanDiag A ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at f
    exact hd (by linarith)
  have hr : ratioT A s = Real.exp (t - v) := by
    rw [ratioT, div_eq_iff h₁]
    apply mul_left_cancel₀ (Real.exp_ne_zero (-t))
    rw [← e, ← mul_assoc, ← Real.exp_add, show -t + (t - v) = -v by ring]
  have hp : productT A s = Real.exp (-v - t) := by
    rw [productT, div_eq_iff h₂, show -v - t = -v + -t by ring, Real.exp_add, f]
  have ht' : timeT A s = t := by
    rw [timeT, hp, hr, ← Real.exp_sub, Real.log_exp]
    ring
  have hv' : timeV A s = v := by rw [timeV, ht', hr, Real.log_exp]; ring
  have cr : ContinuousAt (ratioT A) s := by
    unfold ratioT
    refine ContinuousAt.div ?_ ?_ h₁ <;> unfold bias <;> fun_prop (disch := positivity)
  have cp : ContinuousAt (productT A) s := by
    unfold productT
    refine ContinuousAt.div ?_ ?_ h₂ <;> unfold spanRaw <;> fun_prop (disch := positivity)
  have hr' : 0 < ratioT A s := hr.symm ▸ Real.exp_pos _
  have hp' : 0 < productT A s := hp.symm ▸ Real.exp_pos _
  have ct : ContinuousAt (timeT A) s :=
    (((cp.div cr hr'.ne').log (div_pos hp' hr').ne').div_const _).neg
  have cv : ContinuousAt (timeV A) s := ct.sub (cr.log hr'.ne')
  filter_upwards [cr.eventually (lt_mem_nhds hr'), cp.eventually (lt_mem_nhds hp'),
    ct.eventually (lt_mem_nhds (ht'.symm ▸ ht : 0 < timeT A s)),
    cv.eventually (gt_mem_nhds (hv'.symm ▸ hT : timeV A s < T)),
    ct.eventually_lt cv (by rw [ht', hv']; exact htv)] with u r p t' v' htv'
  exact ⟨_, v', _, le_of_lt t', htv', solve_times A u r p⟩

end WP.Geometry.HyperbolicGaps.Normal
