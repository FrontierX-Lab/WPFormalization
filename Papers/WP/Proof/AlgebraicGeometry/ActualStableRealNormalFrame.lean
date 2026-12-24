import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPersistence

/-! Framed deck elements give genuine off-diagonal returns with transverse crossing data. -/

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

def matrix (g : G) : SL(2, ℝ) :=
  (wallFrame U o ho i)⁻¹ * (g : SL(2, ℝ)) * wallFrame U o ho i

theorem matrix_inv (g : G) : (matrix o ho i g)⁻¹ = matrix o ho i g⁻¹ := by
  simp only [matrix, mul_inv_rev, inv_inv, Subgroup.coe_inv, mul_assoc]

theorem matrix_mul (g h : G) : matrix o ho i (g * h) = matrix o ho i g * matrix o ho i h := by
  simp only [matrix, Subgroup.coe_mul]
  group

theorem matrix_ray (g : G) (s t v : ℝ) :
    g • ray o ho i s t = ray o ho i s v ↔
      matrix o ho i g • fermiPoint t s = fermiPoint v s := by
  change (g : SL(2, ℝ)) • (wallFrame U o ho i • fermiPoint t s) =
    wallFrame U o ho i • fermiPoint v s ↔ _
  rw [matrix, mul_smul, mul_smul, inv_smul_eq_iff]

theorem matrix_trace [IsCancelSMul G ℍ] (g : G) : 2 ≤ |tau (matrix o ho i g)| := by
  have ht := trace_conjugate (g : SL(2, ℝ)) (wallFrame U o ho i)⁻¹
  rw [inv_inv] at ht
  have h := abs_trace_ge_two_of_signed_mem G (g : SL(2, ℝ)) (Or.inl g.property)
  rw [← ht, Matrix.trace_fin_two] at h
  exact h

theorem start_mem (t : ℝ) :
    wallFrame U o ho i • axis t ∈ i.val := by
  rw [← (wallFrame_spec U o ho i).1]
  exact mem_range_self t

theorem matrix_positive (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (g : G) (hn : i ≠ move hG g i) (s : ℝ) :
    0 < (matrix o ho i g • axis s).re := by
  let z := (g : SL(2, ℝ)) • (wallFrame U o ho i • axis s)
  have hz : z ∈ (move hG g i).val := ⟨_, start_mem o ho i s, rfl⟩
  have hu := hc.frontier_subset ((move hG g i).property.choose_spec.2 hz)
  rw [matrix, mul_smul, mul_smul]
  apply lt_of_le_of_ne (wall_inside_nonneg U hv o ho i z hu)
  intro he
  have hi : z ∈ i.val := by
    rw [← (wallFrame_spec U o ho i).1]
    exact (frame_axis_iff _ _).mpr he.symm
  exact Set.disjoint_left.mp (boundaryWall_disjoint U hb i _ hn) hi hz

theorem matrix_transverse (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (g : G) (hn : i ≠ move hG g i) :
    spanDiag (matrix o ho i g) ≠ 0 := by
  let A := matrix o ho i g
  have h₀ : 0 < (A • axis 0).re := matrix_positive hG o ho i hc hv hb g hn 0
  have h₁ : 0 < (A⁻¹ • axis 0).re := by
    rw [show A⁻¹ = matrix o ho i g⁻¹ from matrix_inv o ho i g]
    exact matrix_positive hG o ho i hc hv hb g⁻¹ (inverse_target hG g i i hn.symm) 0
  have hi := div_pos h₀ (A • axis 0).im_pos
  have hj := div_pos h₁ (A⁻¹ • axis 0).im_pos
  rw [smul_axis_re_div_im, Real.exp_zero, mul_one, div_one] at hi hj
  norm_num [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hj
  intro he
  have hd : A 0 0 = A 1 1 := sub_eq_zero.mp he
  rw [hd] at hi hj
  linarith

end WP.Geometry.HyperbolicGaps.Normal
