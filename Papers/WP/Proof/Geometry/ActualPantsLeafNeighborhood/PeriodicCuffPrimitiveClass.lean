import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningOldCuffWalk
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

/-! The selected cuff direction and origin specify the same unoriented
primitive loop as the original complete projected geodesic. -/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking WP.V5.Stage1.LeafNeighborhood
open PrimitiveAxisBridge FreeLoops

/-- One exact traversal of a lifted primitive line is in its original
unoriented free homotopy class, with either physical frame direction. -/
theorem actual_periodic_cuff_loop_primitive_class
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (g : Γ) (u : ℝ → ℍ) (hu : Isometry u)
    (hRange : range u = axisLift Γ c g) (L : ℝ) (hL : L = Classes.length Γ c)
    (hPer : Periodic (OrbitSurface.projection Γ ∘ u) L) :
    (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
      (actualPeriodicProjectedCuff Γ u hu L hPer) := by
  let w := Classes.representative Γ c
  let f := OrbitSurface.projection Γ ∘ w.axis
  let p := actualPeriodicProjectedCuff Γ u hu L hPer
  have hPeriod : Periodic f L := hL.symm ▸ (primitiveAxis_period_isLeast Γ w).1.2
  have hC : Continuous f := (OrbitSurface.continuous_projection Γ).comp w.isometry.continuous
  have hLift : range u ⊆ range (cutLiftAxis Γ c g) := (hRange.trans (cutLiftAxis_range Γ c g).symm).subset
  have hOld : ∀ t : unitInterval, (primitiveLoop Γ w).map t = f (t.val * L) := by
    intro t
    change f (t.val * Classes.length Γ c) = f (t.val * L)
    rw [hL]
  obtain ⟨v,hv | hv⟩ := actual_coincident_axis_parameters
    (cutLiftAxis Γ c g) u (cutLiftAxis_isometry Γ c g) hu hLift
  · apply Or.inl
    apply freelyHomotopic_of_parameter_shift f hC L v hPeriod _ p hOld
    intro t
    change OrbitSurface.projection Γ (u (t.val * L)) = _
    rw [hv]
    exact (OrbitSurface.projection_smul Γ g _).trans (congrArg f (add_comm _ _))
  · apply Or.inr
    apply freelyHomotopic_of_parameter_shift f hC L (v-L) hPeriod _ p.reverse hOld
    intro t
    change OrbitSurface.projection Γ (u ((1-t.val) * L)) = _
    rw [hv]
    refine (OrbitSurface.projection_smul Γ g _).trans (congrArg f ?_)
    ring

end WP.Geometry.HyperbolicModel.FiniteCut
