import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiConnected

/-! The smooth locus in an actual chart contains connected punctured neighbourhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set Metric Function
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Pieces Physical
namespace Drop.Cycles

variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "d₀" => WP.dimension g n
local notation "c" => complexify d₀
local notation "X" => Model d₀

open Physical.SmoothCurves _root_.AlgebraicGeometry

theorem connected_smooth (i : Index (families hr)) {x : X}
    (hx : x ∈ (domains hr i).coordinates.domain) {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ S : Set X, IsOpen S ∧ IsConnected S ∧ S ⊆ V ∧
      (∀ y ∈ S, Smooth ((domains hr).curve i y).prestable.projection) ∧
      ∀ᶠ y in 𝓝 x, Smooth ((domains hr).curve i y).prestable.projection → y ∈ S := by
  have h₀ : (c).symm x ∈ (charts hr).C.chart i := by
    change c ((c).symm x) ∈ (domains hr i).coordinates.domain
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨C⟩ := Poincare.adapted hr i _ h₀
  have h : (c) ⁻¹' V ∈ 𝓝 ((c).symm x) := by
    apply (c).continuous.continuousAt
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨S,ho,hs,hS,hh⟩ := adapted_open C h
  refine ⟨(c) '' S,(c).isOpenMap _ ho,hs.image _ (c).continuous.continuousOn,
    image_subset_iff.mpr (fun _ hu => (hS hu).2),?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hS hy).1.2
  filter_upwards [(c).symm.continuous.continuousAt.eventually hh,
    (domains hr i).coordinates.isOpen.eventually_mem hx] with y hy hy' hsm
  refine ⟨(c).symm y,hy ?_,(c).apply_symm_apply _⟩
  constructor
  · rwa [ContinuousLinearEquiv.apply_symm_apply]
  rwa [ContinuousLinearEquiv.apply_symm_apply]

theorem smooth_frequent (i : Index (families hr)) {x : X}
    (hx : x ∈ (domains hr i).coordinates.domain) :
    ∃ᶠ y in 𝓝 x, Smooth ((domains hr).curve i y).prestable.projection := by
  intro h
  obtain ⟨_,_,⟨⟨y,hy⟩,_⟩,hS,hs,_⟩ := connected_smooth hr i hx h
  exact hS hy (hs y hy)

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
