import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianAngle

/-! The two actual connected regions adjacent to the axis occupy opposite radial sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

variable (e : Physical.Holonomy.Goldman.Periods.Filling.punctured (referenceCentre P (Fin.last 3))
    ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (H : ℂ ≃ₜ ℂ)

variable {a : PSLAxis R.val} (s : CutSides a) (ρ : Circle ≃ₜ Circle)
local notation "f" => planeRead P e H

variable (hr : ∀ u : unitInterval, planeRead P e H (a.axis (u.val * a.period)) =
    (ρ (circleParam u.val) : ℂ))

theorem side_connected (c : CutComponent a) : IsPreconnected (componentRegion a c) := by
  obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
  have he : {x : CutPoint a | ConnectedComponents.mk x = c} = connectedComponent z := by
    rw [←hz]
    ext x
    exact ConnectedComponents.coe_eq_coe'
  rw [componentRegion,he]
  exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn

include hr in
theorem unit_trace (z : ℍ) : ‖f z‖ = 1 ↔ z ∈ translatedWalls a := by
  constructor
  · intro h
    let w : Circle := ⟨f z, mem_sphere_zero_iff_norm.mpr h⟩
    obtain ⟨t,ht,he⟩ := circleParam_surjOn (mem_univ (ρ.symm w))
    have hx : f (a.axis (t * a.period)) = f z := by
      rw [read_axis P e H ρ hr, he, ρ.apply_symm_apply]
    obtain ⟨d,hd⟩ := read_eq P e H hx
    exact mem_iUnion.mpr ⟨d,_,⟨_,rfl⟩,hd⟩
  · intro h
    obtain ⟨d,_,⟨t,rfl⟩,rfl⟩ := mem_iUnion.mp h
    rw [read_deck]
    have he := read_axis P e H ρ hr (t / a.period)
    rw [div_mul_cancel₀ _ a.period_pos.ne'] at he
    rw [he,Circle.norm_coe]

include hr in
theorem side_norm (c : CutComponent a) :
    (∀ z ∈ componentRegion a c, ‖f z‖ < 1) ∨
    (∀ z ∈ componentRegion a c, 1 < ‖f z‖) := by
  have hn (z : ℍ) (hz : z ∈ componentRegion a c) : ‖f z‖ ≠ 1 := by
    obtain ⟨x,_,rfl⟩ := hz
    exact fun h => x.property ((unit_trace P e H ρ hr x).mp h)
  by_contra! hu
  obtain ⟨⟨x,hx,he⟩,⟨y,hy,hg⟩⟩ := hu
  obtain ⟨z,hz,hz'⟩ := (side_connected c).intermediate_value hy hx
    (read_continuous P e H).norm.continuousOn ⟨hg,he⟩
  exact hn z hz hz'

include hr in
theorem opposite :
    ((∀ z ∈ componentRegion a s.left, ‖f z‖ < 1) ∧
      (∀ z ∈ componentRegion a s.right, 1 < ‖f z‖)) ∨
    ((∀ z ∈ componentRegion a s.left, 1 < ‖f z‖) ∧
      (∀ z ∈ componentRegion a s.right, ‖f z‖ < 1)) := by
  let c := a.axis 0
  have hc : f c ∈ sphere (0:ℂ) 1 := by
    have he := read_axis P e H ρ hr 0
    rw [zero_mul] at he
    exact mem_sphere_zero_iff_norm.mpr (he ▸ Circle.norm_coe _)
  let U := axisWall a ∪ componentRegion a s.left ∪ componentRegion a s.right
  have hU : U ∈ 𝓝 c := axis_adjacent s
  have hw (z : ℍ) (hz : z ∈ axisWall a) : ‖f z‖ = 1 := by
    obtain ⟨t,rfl⟩ := hz
    have he := read_axis P e H ρ hr (t / a.period)
    rw [div_mul_cancel₀ _ a.period_pos.ne'] at he
    rw [he,Circle.norm_coe]
  have hf : f '' U ∈ 𝓝 (f c) := (read_open P e H).image_mem_nhds hU
  rcases side_norm P e H ρ hr s.left with h | h <;>
    rcases side_norm P e H ρ hr s.right with k | k
  · rw [← frontier_closedBall _ one_ne_zero, frontier_eq_closure_inter_closure] at hc
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := mem_closure_iff_nhds.mp hc.2 _ hf
    exfalso
    apply he
    rw [mem_closedBall,dist_zero_right]
    rcases hx with (hx | hx) | hx
    · exact (hw x hx).le
    · exact (h x hx).le
    · exact (k x hx).le
  · exact Or.inl ⟨h,k⟩
  · exact Or.inr ⟨h,k⟩
  · rw [← frontier_ball _ one_ne_zero] at hc
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := mem_closure_iff_nhds.mp hc.1 _ hf
    rw [mem_ball_zero_iff] at he
    exfalso
    apply he.not_ge
    rcases hx with (hx | hx) | hx
    · exact (hw x hx).ge
    · exact (h x hx).le
    · exact (k x hx).le

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
