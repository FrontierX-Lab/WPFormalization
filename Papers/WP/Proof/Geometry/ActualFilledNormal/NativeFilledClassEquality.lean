import Papers.WP.Proof.Geometry.ActualFilledNormal.NativeObservedFilledBall
import Papers.WP.Proof.Geometry.ProperMeasuredGluing.MeasuredLimit

/-! The exact original filling is determined by the unframed old
pointed class, including for infinite-area native sources. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Statements
open WP.V5.Local.Representation (SurfaceGroup Deck)
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.MeasuredGeometry

/-- Equality of the exact complete original old pointed classes forces
equality of the completed filled classes, using their original analytic
tensors and physical area, independently of a supplied SL lift. -/
theorem group_filled_class_eq_of_native_old_class_eq (H : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Δ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (o p : ℍ)
    (hObs : toProperGHP (quotientPointedAt H Γ (WP.V5.Local.Representation.projection Γ o)) =
      toProperGHP (quotientPointedAt H Δ (WP.V5.Local.Representation.projection Δ p))) :
    toProperGHP (groupPointed l.group (oldPoint l.group (OrbitSurface.projection l.group o))) =
      toProperGHP (groupPointed m.group (oldPoint m.group (OrbitSurface.projection m.group p))) := by
  let x := OrbitSurface.projection l.group o
  let y := OrbitSurface.projection m.group p
  let X := groupPointed l.group (oldPoint l.group x)
  let Y := groupPointed m.group (oldPoint m.group y)
  obtain ⟨a,ha,hx⟩ := exists_group_old_root_shallow l.group x
  obtain ⟨b,hb,hy⟩ := exists_group_old_root_shallow m.group y
  let τ := max a b
  have hτ : 0 ≤ τ := ha.trans (le_max_left _ _)
  have hX : x ∈ groupRootDepthCore l.group τ :=
    groupRootDepthCore_mono l.group (le_max_left _ _) hx
  have hY : y ∈ groupRootDepthCore m.group τ :=
    groupRootDepthCore_mono m.group (le_max_right _ _) hy
  apply (ProperZero.proper_quotient_relation_bridges X Y).1.mpr
  apply ProperGluing.measured_isometry_of_cofinal_balls X Y
  intro n
  let R : ℝ≥0 := n
  obtain ⟨r₀,_,hLocal⟩ := group_filled_ball_eq_of_native_quotientBallAt_eq R τ hτ
  have hOld := congrArg (fun w : ProperGHP => measuredBall w r₀) hObs
  rw [measuredBall_mk,measuredBall_mk] at hOld
  have hNew := hLocal H Γ Δ l m o p r₀ le_rfl hX hY hOld
  have heq : Equivalence (fun U V : CompactPointedMeasured =>
      RootedMeasuredIsometry U.toPointedMeasured V.toPointedMeasured) :=
    ⟨fun U => ProperZero.measured_refl U.toPointedMeasured, fun h => ProperZero.measured_symm h,
      fun h k => ProperZero.measured_trans h k⟩
  refine ⟨R,by simp [R],?_⟩
  exact heq.eqvGen_iff.mp (Quot.eqvGen_exact hNew)

end WP.V5.Spectral.ActualFilledNormal
