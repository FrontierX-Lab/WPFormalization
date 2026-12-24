import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropSmoothRank
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDisintegration

/-! Almost every parameter of the specified base presents a smooth curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch

open MeasureTheory SmoothingDensity WP.Geometry.Prestable

namespace Drop

theorem ae_curve (i : Index (families hr)) :
    ∀ᵐ x : RealModel (WP.dimension g n),
      complexify _ x ∈ ((domains hr) i).coordinates.domain →
        Smooth ((domains hr).curve i (complexify _ x)).prestable.projection := by
  filter_upwards [Submersion.ae_smooth (domains hr) (atlas hr) i] with x hx hi
  let F := ((domains hr).family i).family
  let U := good F
  let z := ((domains hr) i).coordinates.point (complexify _ x)
  have hz : Set.range z ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hx hi
  let y := IsOpenImmersion.lift U.ι z hz
  let a := (Tail.stage F U.ι y z (IsOpenImmersion.lift_fac _ _ hz)).inv
  let _ := good_smooth F
  change Smooth (cartesianStableFamily F z).prestable.projection
  rw [← a.hom_over]
  change Smooth (a.iso.hom ≫ pullback.snd (cartesianStableFamily F U.ι).prestable.projection y)
  infer_instance
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
