import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPeripheral

/-! The framed transition to an actual second wall and its conjugated peripheral generator. -/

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

def link (j : BoundaryWall U) := (wallFrame U o ho i)⁻¹ * wallFrame U o ho j

theorem link_positive (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) {j : BoundaryWall U} (hn : i ≠ j) (s : ℝ) :
    0 < (link o ho i j • axis s).re := by
  have h := start_mem o ho j s
  rw [link, mul_smul]
  apply lt_of_le_of_ne (wall_inside_nonneg U hv o ho i _
    (hc.frontier_subset (j.property.choose_spec.2 h)))
  intro he
  have hi : wallFrame U o ho j • axis s ∈ i.val := by
    rw [← (wallFrame_spec U o ho i).1]
    exact (frame_axis_iff _ _).mpr he.symm
  exact Set.disjoint_left.mp (boundaryWall_disjoint U hb _ _ hn) hi h

theorem link_inv (j : BoundaryWall U) : (link o ho i j)⁻¹ = link o ho j i := by
  rw [link, link, mul_inv_rev, inv_inv]

theorem link_matrix (j : BoundaryWall U) (g : G) :
    link o ho i j * matrix o ho j g * (link o ho i j)⁻¹ = matrix o ho i g := by
  unfold link matrix
  group

theorem same.inv {A B : SL(2, ℝ)} (h : same A B) : same A⁻¹ B⁻¹ := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr (specialLinear_inv_neg _)

theorem frame_link {j : BoundaryWall U} {P : SL(2, ℝ)} (h : same (link o ho i j) P)
    (g : G) : same (matrix o ho i g) (P * matrix o ho j g * P⁻¹) := by
  rw [← link_matrix o ho i j g]
  exact (h.mul (Or.inl rfl)).mul h.inv

theorem frame_period {j : BoundaryWall U} {P : SL(2, ℝ)} (h : same (link o ho i j) P)
    {y : ℝ} (hy : period o ho j G y) :
    ∃ k : G, move hG k j = j ∧ same (matrix o ho i k) (peripheral P y) ∧
      same (matrix o ho j k) (diagonal (-y)) := by
  obtain ⟨k, hk, hk'⟩ := shift_fix hG o ho j hy (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hk'
  have h₀ : same P P := Or.inl rfl
  exact ⟨k, hk, (frame_link o ho i h k).trans ((h₀.mul hk').mul h₀.inv), hk'⟩

theorem link_shadow {j : BoundaryWall U} {P : SL(2, ℝ)} (h : same (link o ho i j) P)
    (hP : aligned P) {y : ℝ} (hy : 0 < y) :
    shadow o ho i j = Ioo (farTip (peripheral P y)) (leftTip (peripheral P y)) := by
  rw [← peripheral_shadow hP hy, shadow]
  change {s | polynomial (link o ho j i) (Real.exp s) < 0} = _
  rw [← link_inv]
  rcases h.inv with he|he
  · rw [he]
  rw [he]
  simp only [polynomial, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul,
    ← neg_add, mul_neg, neg_neg]

end WP.Geometry.HyperbolicGaps.Normal
