import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiBox

/-! Connected patches in adapted charts meet every nearby smooth fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set Metric Function
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Pieces Physical
namespace Drop.Cycles

variable {d : ℕ}

theorem adapted_open {U : Set (RealModel d)} {x : RealModel d}
    (C : Poincare.Coordinates U x) {V : Set (RealModel d)} (hv : V ∈ 𝓝 x) :
    ∃ S : Set (RealModel d), IsOpen S ∧ IsConnected S ∧ S ⊆ U ∩ V ∧
      ∀ᶠ y in 𝓝 x, y ∈ U → y ∈ S := by
  have hd : HasStrictFDerivAt C.coord C.linear.toContinuousLinearMap x := by
    rw [← C.derivative.fderiv]
    exact C.smooth.hasStrictFDerivAt (by simp)
  let p := hd.toOpenPartialHomeomorph C.coord
  have hx : x ∈ p.source := hd.mem_toOpenPartialHomeomorph_source
  have hp : p x = 0 := C.center
  have hm : ∀ᶠ z in 𝓝 (0 : Model d), z ∈ p.target ∧ p.symm z ∈ V ∧
      (p.symm z ∈ U ↔ ∀ j ∈ C.axes, z j ≠ 0) := by
    rw [← hp]
    have h := p.continuousAt_symm (p.map_source hx)
    have h₀ : ∀ᶠ y in 𝓝 (p.symm (p x)), y ∈ V ∧
        (y ∈ U ↔ ∀ j ∈ C.axes, p y j ≠ 0) := by
      rw [p.left_inv hx]
      exact inter_mem hv C.exact_locus
    filter_upwards [p.open_target.eventually_mem (p.map_source hx),h.eventually h₀]
      with z hz hz'
    rw [p.right_inv hz] at hz'
    exact ⟨hz,hz'⟩
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hm
  let B := puncturedBox C.axes r
  have hb : B ⊆ p.target := fun z hz => (ht hz.1).1
  refine ⟨p.symm '' B,?_,?_,?_,?_⟩
  · exact p.symm.isOpen_image_of_subset_source (box_open _ _) hb
  · exact (box_connected _ hr).image p.symm (p.symm.continuousOn.mono hb)
  · rintro _ ⟨z,hz,rfl⟩
    have h := ht hz.1
    exact ⟨h.2.2.mpr hz.2,h.2.1⟩
  filter_upwards [p.open_source.eventually_mem hx,C.exact_locus,
    (p.continuousAt hx).eventually (ball_mem_nhds _ hr)] with y hy hy' hy₀ hu
  rw [hp] at hy₀
  exact ⟨p y,⟨hy₀,hy'.mp hu⟩,p.left_inv hy⟩

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
