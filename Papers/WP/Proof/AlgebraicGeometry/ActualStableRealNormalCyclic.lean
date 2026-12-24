import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalGeneration

/-! Cyclic ambiguity of the actual transporters of one wall. -/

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

theorem axis_of_same {a : G} {x : ℝ}
    (h : same (matrix o ho i a) (diagonal x)) (s : ℝ) :
    (a : SL(2, ℝ)) • conjugateAxis (wallFrame U o ho i) s =
      conjugateAxis (wallFrame U o ho i) (s + x) := by
  have he := h.applied (axis s)
  rw [matrix, mul_smul, mul_smul, diagonal_axis, inv_smul_eq_iff] at he
  exact he

theorem element_of_same [IsCancelSMul G ℍ] {a b : G}
    (h : same (matrix o ho i a) (matrix o ho i b)) : a = b := by
  apply IsCancelSMul.right_cancel a b (conjugateAxis (wallFrame U o ho i) 0)
  have he := h.applied (axis 0)
  simp only [matrix, mul_smul] at he
  exact (MulAction.injective _).eq_iff.mp he

theorem fix_power [IsCancelSMul G ℍ] {x : ℝ} (hx : period o ho i G x)
    {a : G} (h : same (matrix o ho i a) (diagonal x))
    (g : G) (hg : move hG g i = i) : ∃ k : ℤ, g = a ^ k := by
  obtain ⟨k, hk⟩ := fix_shift hG o ho i hx g hg
  refine ⟨k, IsCancelSMul.right_cancel _ _ (conjugateAxis (wallFrame U o ho i) 0) ?_⟩
  change (g : SL(2, ℝ)) • conjugateAxis (wallFrame U o ho i) 0 =
    ((a : SL(2, ℝ)) ^ k) • conjugateAxis (wallFrame U o ho i) 0
  rw [axis_of_same o ho i hk, PrimitiveRoots.zpow_smul_axis a _ x (axis_of_same o ho i h)]

theorem same_move_mem [IsCancelSMul G ℍ] {x : ℝ} (hx : period o ho i G x)
    {a : G} (h : same (matrix o ho i a) (diagonal x))
    {H : Subgroup G} (ha : a ∈ H)
    {g k : G} (hk : k ∈ H) (he : move hG g i = move hG k i) : g ∈ H := by
  obtain ⟨p, hp⟩ := fix_power hG o ho i hx h (k⁻¹ * g) (by rw [move_mul, he, move_inv])
  rw [inv_mul_eq_iff_eq_mul.mp hp]
  exact H.mul_mem hk (H.zpow_mem ha p)

end WP.Geometry.HyperbolicGaps.Normal
