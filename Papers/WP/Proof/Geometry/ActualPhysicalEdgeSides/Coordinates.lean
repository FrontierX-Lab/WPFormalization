import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.CatalogueSheets
import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.SideBoxes
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PhysicalSides
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel

/-- Actual orientation-preserving primitive axis normalization yields
real TWO-SIDED tube coordinates, with the original physical parameter. -/
theorem primitive_axis_tube_coordinates (S:QuotientSurface.{u})
    (a:PrimitiveAxis S.Γ S.domain) :
    ∃H:(ℝ×ℝ)≃ₜℍ,∀t:ℝ,H (t,0)=a.axis t:=by
  obtain ⟨M,hM⟩:=S.orientation_preserving a.deck
  have ht:∀t,M • a.axis t=a.axis (t+a.period):=fun t=>(hM _).symm.trans (a.translates t)
  have hm:=Axial.AxisClassification.hyperbolic_of_positive_axis M a.axis a.isometry a.period a.period_pos ht
  obtain ⟨s,hs⟩:=Axial.Uniqueness.axis_eq_shift M hm a.axis a.isometry a.period a.period_pos ht
  let P:=Axial.Classification.conjugator M hm
  let H: (ℝ×ℝ)≃ₜℍ:=((Homeomorph.prodComm ℝ ℝ).trans
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight s))).trans
      (Axial.CyclicCoordinates.planeCoordinates.symm.trans (Homeomorph.smul P))
  refine ⟨H,fun t=>?_⟩
  rw [hs t]
  change P • Axial.CyclicCoordinates.planeCoordinates.symm (0,t+s)=P • Axial.axis (t+s)
  congr 1
  apply UpperHalfPlane.ext_re_im <;> simp [Axial.CyclicCoordinates.planeCoordinates,Axial.axis]

/-- In those actual coordinates, the full primitive line is exactly the
zero normal coordinate. -/
theorem tube_line_iff (H:(ℝ×ℝ)≃ₜℍ) (a:ℝ→ℍ) (hH:∀t,H (t,0)=a t) (p:ℝ×ℝ) :
    H p∈range a ↔ p.2=0:=by
  constructor
  · rintro ⟨t,ht⟩
    have he:p=(t,0):=H.injective (ht.symm.trans (hH t).symm)
    exact congrArg Prod.snd he
  · intro hp
    refine ⟨p.1,?_⟩
    rw [←hH p.1]
    exact congrArg H (Prod.ext rfl hp.symm)

/-- A true axis-neighborhood yields real open side rectangles. This is
ordinary topology of the actual tube homeomorphism, without a metric
collar, side-assignment or area datum. -/
theorem tube_rectangle_inside (H:(ℝ×ℝ)≃ₜℍ) (t:ℝ) (U:Set ℍ)
    (hU:IsOpen U) (hx:H (t,0)∈U) :
    ∃r>0,∀p:ℝ×ℝ,|p.1-t|<r → |p.2|<r → H p∈U:=by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp ((hU.preimage H.continuous).mem_nhds hx)
  refine ⟨r,hr,fun p hp1 hp2=>hball ?_⟩
  simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using And.intro hp1 hp2

end WP.V5.Stage1.PhysicalSides
