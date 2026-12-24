import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.EndEmbedding
import Papers.WP.Proof.Geometry.Classical.FiniteAreaProperEnd
import Papers.WP.Proof.Geometry.ActualPhysicalBoundary.NormalGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.NativeCusp
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open StrongTrace NativeFaces NativeFaceMetric

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The original native proper end, transported into its own complete K
quotient. The WHOLE source open cylinder is already interior by a true
IOD proof, so no unsupported end truncation or ambient-openness field is
needed. Every actual end condition is proved in ambientCuspEnd. -/
def actualAmbientCuspEnd (C : Set (Q).model.surface.Point)
    (e : (LoopCircle × ℝ) ≃ₜ C) (f : ClosedLoop (Q).model.surface.Point)
    (E : CuspEndBoundedBy f) (hEC : range E.map ⊆ C) :
    CuspEndBoundedBy (mapClosedLoop J f) :=
  ambientCuspEnd J (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon) C
    (actual_cusp_cylinder_open_interior B hc l s z hz N hN hNon C e).1 f E hEC

/-- Actual whole-end area is finite by the SAME native measure and
area-image identity, not by assuming a complete quotient has finite area. -/
theorem actualAmbientCuspEnd_finite_area (C : Set (Q).model.surface.Point)
    (e : (LoopCircle × ℝ) ≃ₜ C) (f : ClosedLoop (Q).model.surface.Point)
    (E : CuspEndBoundedBy f) (hEC : range E.map ⊆ C) :
    OrbitSurface.area K (range (actualAmbientCuspEnd B hc l s z hz N hN hNon C e f E hEC).map) ≠ ⊤ := by
  rw [show range (actualAmbientCuspEnd B hc l s z hz N hN hNon C e f E hEC).map =
      J '' range E.map from ambientCuspEnd_range J _ C _ f E hEC,
    ←actual_native_area_eq_orbit_image B hc l s z hz N hN hNon]
  exact ne_top_of_le_ne_top (Q).model.surface.finite_area (measure_mono (subset_univ _))

/-- The generic ordinary proper-end theorem is applied ONLY after all
actual ambient end conditions and finite end area are genuinely proved.
This is the end subgroup; the whole-face subgroup is a separate OWN step. -/
theorem actual_native_end_parabolic (C : Set (Q).model.surface.Point)
    (e : (LoopCircle × ℝ) ≃ₜ C) (f : ClosedLoop (Q).model.surface.Point)
    (E : CuspEndBoundedBy f) (hEC : range E.map ⊆ C)
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' range E.map) :
    ∃ δ : K, δ ≠ 1 ∧ |Matrix.trace (δ : SL(2,ℝ)).val| = 2 ∧
      (∀ η : K, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ) ∧
      MulAction.stabilizer K (connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' range E.map)) x) =
        Subgroup.zpowers δ := by
  have h := WP.Geometry.Classical.finite_area_proper_end_parabolic K
    (PhysicalBoundary.actual_cutGroup_FG B hc l s z hz N hN hNon) _
    (actualAmbientCuspEnd B hc l s z hz N hN hNon C e f E hEC)
    (actualAmbientCuspEnd_finite_area B hc l s z hz N hN hNon C e f E hEC) x
  have hr : range (actualAmbientCuspEnd B hc l s z hz N hN hNon C e f E hEC).map = J '' range E.map :=
    ambientCuspEnd_range J _ C _ f E hEC
  rw [hr] at h
  exact h hx

end WP.V5.Stage1.NativeCusp
