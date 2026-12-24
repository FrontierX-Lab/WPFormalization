import Papers.WP.Proof.Local.FunnelMover.Frontier
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.FunnelMover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicBoundary

/-- An ACTUAL axial PSL isometry preserving a whole geodesic has that exact
minimum-displacement axis. Only a SINGLE SL representative is used; no
free raw SL preimage or global spin choice is introduced. -/
theorem axisSet_eq_preserved_line (g : PSL2) (hg : IsAxial g) (P : SL(2,ℝ))
    (hLine : g • range (conjugateAxis P)=range (conjugateAxis P)) :
    axisSet g=range (conjugateAxis P) := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
  let M : SL(2,ℝ) := P⁻¹*A*P
  have hPres (t : ℝ) : M • axis t ∈ range axis := by
    have hA : A • conjugateAxis P t ∈ range (conjugateAxis P) :=
      hLine.subset ⟨_,mem_range_self t,rfl⟩
    obtain ⟨s,hs⟩ := hA
    refine ⟨s,?_⟩
    have he := congrArg (fun z : UpperHalfPlane => P⁻¹ • z) hs
    simpa only [M,conjugateAxis,mul_smul,inv_smul_smul] using he
  have ht : 2 < |Matrix.trace M.val| := by
    have he : Matrix.trace M.val=Matrix.trace A.val := by
      simpa only [M,inv_inv] using trace_conjugate A P⁻¹
    rw [he]
    exact (isAxial_mk_iff A).mp hg
  obtain ⟨hb,hc⟩ := offDiagonal_zero_of_diameter M ht.le (diameter_of_axis_range M hPres)
  let r := Real.log (M 0 0 ^ 2)
  have hShift (t : ℝ) : A • conjugateAxis P t=conjugateAxis P (t+r) := by
    have he := congrArg (fun z : UpperHalfPlane => P • z) (smul_axis_of_offDiagonal_zero M hb hc t)
    simpa only [M,conjugateAxis,mul_smul,smul_inv_smul] using he
  have hr0 : r≠0 := by
    intro he
    have hfix : A • conjugateAxis P 0=conjugateAxis P 0 := by rw [hShift,he,add_zero]
    obtain ⟨a,ha,T,hT,hTrans⟩ := hg
    have hBound := psl_period_le_displacement (QuotientGroup.mk A : PSL2) a ha T hT hTrans (conjugateAxis P 0)
    change T≤dist (conjugateAxis P 0) (A • conjugateAxis P 0) at hBound
    rw [hfix,dist_self] at hBound
    linarith
  by_cases hr : 0<r
  · exact axisSet_eq_range _ (conjugateAxis P) (isometry_conjugateAxis P) r hr hShift
  · have hn : 0< -r := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hr) hr0)
    have hReverse (t : ℝ) : A • conjugateAxis P (-t)=conjugateAxis P (-(t+ -r)) := by
      rw [hShift]
      congr 1
      ring
    have he := axisSet_eq_range (QuotientGroup.mk A : PSL2) (fun t => conjugateAxis P (-t))
      ((isometry_conjugateAxis P).comp (isometry_neg : Isometry (fun t : ℝ => -t))) (-r) hn hReverse
    rw [he]
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨-t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨-t,by simp only [neg_neg]⟩

end WP.V5.Local.FunnelMover
