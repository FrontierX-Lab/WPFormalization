import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortBound

/-! Equal small adjacent traces force a tight bound on separation. -/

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


namespace Short

theorem upper_lt {A : SL(2, ℝ)} {x : ℝ} (ha : neighbors A x)
    (he : tau A = -tau (slide A (-x))) (ht : tau A ^ 2 < 5) :
    size A < 5 / 4 * lower x := by
  let D := Real.exp (x / 2)
  have h : 1 < D := Real.one_lt_exp_iff.mpr (half_pos ha.length)
  have hD : 0 < D := Real.exp_pos _
  have hp : 0 < D - 1 := sub_pos.mpr h
  have h₀ : (size A - 1) * (D - 1) ^ 2 = D * tau A ^ 2 := by
    apply mul_right_cancel₀ (by positivity : (D + 1) ^ 2 ≠ 0)
    rw [mul_assoc (size A - 1),size_identity,← he]
    dsimp only [D]
    ring
  have h₁ : size A - 1 < 5 * D / (D - 1) ^ 2 := by
    rw [lt_div_iff₀ (by positivity),h₀,mul_comm (5 : ℝ)]
    exact mul_lt_mul_of_pos_left ht hD
  change size A < 5 / 4 * (1 + 4 * D / (D - 1) ^ 2)
  rw [div_eq_mul_inv] at h₁
  rw [div_eq_mul_inv (4 * D)]
  linarith

theorem size_sq {A : SL(2, ℝ)} {x : ℝ} (ha : neighbors A x)
    (he : tau A = -tau (slide A (-x))) (ht : tau A ^ 2 < 5) :
    size A ^ 2 < 2 * lower x ^ 2 := by
  have h := upper_lt ha he ht
  have h₀ := lower_pos x
  have h₁ := lower_le ha
  have h₂ := (sq_lt_sq₀ (h₀.le.trans h₁) (by positivity)).mpr h
  nlinarith [sq_pos_of_pos h₀]

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)


include hc hv hb hx in
theorem min_size {g : G} (hn : i ≠ move hG g i) :
    lower x ≤ size (matrix o ho i g) := by
  obtain ⟨k,A,hk,he,hA⟩ := neighboring_matrix hG o ho i hc hv hb hx g hn
  have hf : move hG (g⁻¹ * k) i = i := by rw [move_mul,hk,move_inv]
  obtain ⟨p,hp⟩ := fix_shift hG o ho i hx _ hf
  have hs : same (matrix o ho i g) (matrix o ho i g) := Or.inl rfl
  have hm := hs.mul hp
  rw [← matrix_mul,mul_inv_cancel_left] at hm
  have h := lower_le hA
  rw [← size_same he,size_same hm,← slide,size_slide] at h
  exact h

end Short

end WP.Geometry.HyperbolicGaps.Normal
