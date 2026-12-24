import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPositiveDimension

/-! Periods and primitive shifts are intrinsic to each geometric boundary line. -/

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

theorem shifts_moved (g : G) (a : ℝ → ℍ) :
    shifts G (fun s => (g : SL(2, ℝ)) • a s) = shifts G a := by
  ext t
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨g⁻¹ * u * g, fun s => ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul,
      hu, inv_smul_smul]
  rintro ⟨u, hu⟩
  refine ⟨g * u * g⁻¹, fun s => ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul, mul_smul, hu]

theorem period_moved [IsCancelSMul G ℍ] {x : ℝ}
    (hx : period o ho i G x) (g : G) : period o ho (move hG g i) G x := by
  let a := conjugateAxis (wallFrame U o ho i)
  let b := conjugateAxis (wallFrame U o ho (move hG g i))
  let c := fun s => (g : SL(2, ℝ)) • a s
  have he : range c = range b := by
    change range ((fun z : ℍ => (g : SL(2, ℝ)) • z) ∘ a) = _
    rw [range_comp, show range a = _ from (wallFrame_spec U o ho i).1,
      show range b = _ from (wallFrame_spec U o ho (move hG g i)).1]
    rfl
  have hc : Isometry c := (isometry_smul ℍ (g : SL(2, ℝ))).comp (isometry_conjugateAxis _)
  have hb : Isometry b := isometry_conjugateAxis _
  exact ⟨hx.1, (le_antisymm (subset_shifts hb hc he.symm) (subset_shifts hc hb he)).trans
    ((shifts_moved g a).trans hx.2)⟩

theorem same_primitive [IsCancelSMul G ℍ]
    {a : ℝ → ℍ} (ha : Isometry a) (hr : range a = i.val)
    {g : G} {y : ℝ} (hy : ∀ t, (g : SL(2, ℝ)) • a t = a (t + y))
    {u : G} {x : ℝ} (hu : same (matrix o ho i u) (diagonal x)) (he : |x| = |y|) :
    u = g ∨ u = g⁻¹ := by
  let b := conjugateAxis (wallFrame U o ho i)
  have hb : Isometry b := isometry_conjugateAxis _
  have hbr : range b = range a := (wallFrame_spec U o ho i).1.trans hr.symm
  obtain ⟨v, hv⟩ := shift_of_line_preserved G b hb g (fun t => by
    obtain ⟨s, hs⟩ := (show b t ∈ range a from hbr ▸ mem_range_self t)
    rw [hbr, ← hs, hy]
    exact mem_range_self _)
  obtain ⟨s, hs⟩ := (show b 0 ∈ range a from hbr ▸ mem_range_self 0)
  have hd : dist (a s) ((g : SL(2, ℝ)) • a s) =
      dist (b 0) ((g : SL(2, ℝ)) • b 0) := by rw [hs]
  rw [hy, hv, ha.dist_eq, hb.dist_eq, Real.dist_eq, Real.dist_eq,
    show s - (s + y) = -y by ring, zero_add, zero_sub, abs_neg, abs_neg] at hd
  rcases abs_eq_abs.mp (he.trans hd) with h|h
  · left
    apply IsCancelSMul.right_cancel u g (b 0)
    exact (axis_of_same o ho i hu 0).trans (h.symm ▸ hv 0).symm
  right
  apply IsCancelSMul.right_cancel u g⁻¹ (b 0)
  change (u : SL(2, ℝ)) • b 0 = (g : SL(2, ℝ))⁻¹ • b 0
  rw [eq_inv_smul_iff]
  have hh : (u : SL(2, ℝ)) • b 0 = b (0 + x) := axis_of_same o ho i hu 0
  rw [hh, hv, h, neg_add_cancel_right]

end WP.Geometry.HyperbolicGaps.Normal
