import Papers.WP.Proof.Geometry.ActualShortCollarSelection.SourceFiniteArea
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Constants
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Labels
import Papers.WP.Proof.Geometry.ParabolicThinCoverage

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RegularizationCore
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.SourceCuspFilling
open Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Every original parabolic small mover, including proper powers and
both SL signs, enters one of the COMPLETE original labeled cusp tails. -/
theorem original_parabolic_small_covered (gamma : C.lift.group) (hgamma : gamma ≠ 1)
    (ht : |Matrix.trace (gamma:SL(2,ℝ)).val| = 2) (z : ℍ)
    (hz : dist z ((gamma:SL(2,ℝ)) • z) < collarDelta) :
    ∃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group z ∈
      range (uniformTail C j (1/8) (by norm_num)) := by
  have he : z ∈ WP.Geometry.HyperbolicCusps.displacementRegion gamma (1/8) := by
    have hdelta : collarDelta ≤ (1/4:ℝ) := min_le_right _ _
    change dist z ((gamma:SL(2,ℝ)) • z) < 2*(1/8:ℝ)
    linarith
  obtain ⟨beta,hbeta,hzbeta⟩ := primitive_cusp_covers_parabolic_small_mover C.lift.group
    gamma hgamma ht (1/8) z he
  let c : ParabolicCuspClass C.lift.group :=
    Quotient.mk (parabolicCuspSetoid C.lift.group) (⟨beta,hbeta⟩ : primitiveParabolics C.lift.group)
  obtain ⟨j,hj⟩ := (sourceCuspEquiv C).surjective c
  have hp : OrbitSurface.projection C.lift.group z ∈ cuspClassRegionAt C.lift.group (1/8) c := by
    rw [cuspClassRegionAt_mk]
    exact ⟨z,hzbeta,rfl⟩
  rw [←hj,sourceCuspEquiv_region,←uniform_tail_range C j (1/8) (by norm_num)] at hp
  exact ⟨j,hp⟩
end WP.V5.Spectral.RegularizationCore
