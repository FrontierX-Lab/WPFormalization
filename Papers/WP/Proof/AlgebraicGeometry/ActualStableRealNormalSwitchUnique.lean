import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSwitchFN

/-! The projective sign chooses a unique return transporter among all stabilizer shifts. -/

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


namespace OrderTrace


theorem switch_slide {A : SL(2, ℝ)} {x : ℝ} (ha : neighbors A x)
    {k : ℤ} (ht : 0 < turn (diagonal (-x)) (slide A (k * x))) : k = 0 := by
  have hh : 0 < tau (diagonal (-x)) := by
    rw [tau,← Matrix.trace_fin_two,trace_diagonal]
    exact mul_pos (by norm_num) (Real.cosh_pos _)
  rw [turn,neg_pos,← slide,slide_add] at ht
  have hm := (tau_slide_strict ha.signs).monotone
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have hl : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hu := hm (show (k : ℝ) * x ≤ -x by nlinarith [ha.length])
    have hv := hm (show (k : ℝ) * x + -x ≤ -x by nlinarith [ha.length])
    exact False.elim (ht.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith [ha.right])) (by linarith [ha.right])))
  · exact hk
  have hl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hu := hm (show 0 ≤ (k : ℝ) * x by nlinarith [ha.length])
  have hv := hm (show 0 ≤ (k : ℝ) * x + -x by nlinarith [ha.length])
  simp only [slide_zero] at hu hv
  exact False.elim (ht.not_ge (mul_nonneg
    (mul_nonneg hh.le (by linarith [ha.left])) (by linarith [ha.left])))

theorem turn_frame (a b : G) :
    turn a.val b.val = turn (matrix o ho i a) (matrix o ho i b) := by
  have h := turn_conj a.val b.val (wallFrame U o ho i)⁻¹
  rw [inv_inv] at h
  exact h.symm

include hG in
theorem switch_unique [IsCancelSMul G ℍ] {x : ℝ} (hx : period o ho i G x)
    {A : SL(2, ℝ)} (ha : neighbors A x) {u b c : G}
    (hu : same (matrix o ho i u) (diagonal (-x)))
    (hb : same (matrix o ho i b) A) (he : move hG b i = move hG c i)
    (ht : 0 < turn u.val c.val) : b = c := by
  obtain ⟨k,hk⟩ := fix_shift hG o ho i hx (b⁻¹ * c) (by rw [move_mul,← he,move_inv])
  have h' := hb.mul hk
  rw [← matrix_mul,mul_inv_cancel_left] at h'
  rw [turn_frame o ho i,turn_same hu h',← slide] at ht
  rw [switch_slide ha ht, Int.cast_zero,zero_mul,← slide,slide_zero] at h'
  exact element_of_same o ho i (hb.trans h'.symm)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
