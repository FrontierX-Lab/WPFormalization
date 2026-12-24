import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCyclic

/-! Adjacent lifts give the same signed matrix for each returning wall. -/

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

theorem unique_slide {A B : SL(2, ℝ)} {x : ℝ}
    (hA : neighbors A x) (hB : neighbors B x) (k : ℤ)
    (h : same B (slide A (k * x))) : A = B := by
  have he : B = slide A (k * x) := by
    rcases h with h|h
    · exact h
    have hu := hB.signs.1
    rw [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at hu
    exact False.elim ((slide_aligned hA.signs (k * x)).1.not_ge (neg_pos.mp hu).le)
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have hl : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hm := (tau_slide_strict hA.signs).monotone
      (show (k : ℝ) * x ≤ -x by nlinarith [hA.length])
    rw [← he] at hm
    linarith [hA.right, hB.left]
  · rw [he, hk, Int.cast_zero, zero_mul, slide_zero]
  have hl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hm := (tau_slide_strict hA.signs).monotone
    (show 0 ≤ (k : ℝ) * x + -x by nlinarith [hA.length])
  rw [slide_zero, ← slide_add, ← he] at hm
  linarith [hA.left, hB.right]

theorem covers_unique [IsCancelSMul G ℍ] {x : ℝ} (hx : period o ho i G x)
    {A B : SL(2, ℝ)} {j : awake hG o ho i}
    (ha : coversAt hG o ho i x A j) (hb : coversAt hG o ho i x B j) : A = B := by
  obtain ⟨a, han, he⟩ := ha.2.1
  obtain ⟨b, hbn, he'⟩ := hb.2.1
  obtain ⟨k, hk⟩ := fix_shift hG o ho i hx (a⁻¹ * b)
    (by rw [move_mul, hbn, ← han, move_inv])
  have hh := he.mul hk
  rw [← matrix_mul, mul_inv_cancel_left] at hh
  exact unique_slide ha.1 hb.1 k (he'.symm.trans hh)

end WP.Geometry.HyperbolicGaps.Normal
