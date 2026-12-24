import Papers.WP.Proof.Geometry.ActualRegularizationCore.Hyperbolic
import Papers.WP.Proof.Geometry.ActualRegularizationCore.Cusps

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RegularizationCore
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.UniformCusps
open Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The literal old region left outside ALL protected collar buffers and
ALL original outer cusp tails. It is not a newly postulated thick set. -/
def unchangedOldRegion : Set (OrbitSurface C.lift.group) :=
  ((⋃ c ∈ allShortClasses C.lift.group (source_actual_area_finite C), classBufferedRegion C.lift.group c) ∪
    ⋃ j : Fin C.atlas.count, range (uniformTail C j (1/8) (by norm_num)))ᶜ

/-- ALL actual nonidentity small movers are covered by the original
modified regions. The classification has no missing parabolic/proper-power
or non-simple branch, and the outside region therefore has a uniform bound. -/
theorem unchanged_all_deck_displacement (z : ℍ)
    (hz : OrbitSurface.projection C.lift.group z ∈ unchangedOldRegion C)
    (gamma : C.lift.group) (hgamma : gamma ≠ 1) :
    collarDelta ≤ dist z ((gamma:SL(2,ℝ)) • z) := by
  by_contra h
  have hsmall := lt_of_not_ge h
  change OrbitSurface.projection C.lift.group z ∉ _ ∪ _ at hz
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem C.lift.group (gamma:SL(2,ℝ)) gamma.property) with hhyper | hpara
  · obtain ⟨c,hc,hp⟩ := original_hyperbolic_small_covered C.lift.group gamma hhyper z hsmall
    apply hz
    exact Or.inl (mem_iUnion.mpr ⟨c,mem_iUnion.mpr
      ⟨(mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mpr hc,hp⟩⟩)
  · obtain ⟨j,hj⟩ := original_parabolic_small_covered C gamma hgamma hpara.symm z hsmall
    exact hz (Or.inr (mem_iUnion.mpr ⟨j,hj⟩))
end WP.V5.Spectral.RegularizationCore
