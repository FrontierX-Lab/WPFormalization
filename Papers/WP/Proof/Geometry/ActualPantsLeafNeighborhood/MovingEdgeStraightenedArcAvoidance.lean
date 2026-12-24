import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.CutArcIdealAvoidance
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole
import Papers.WP.Proof.Topology.FiniteCyclicInterval

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Critical.ShortConfiguration WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops
open scoped UpperHalfPlane MatrixGroups

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local notation "C" => WP.Topology.FiniteCyclicInterval.classics
local notation "E" => sourceIsometry B.surface hc l
local notation "e" => primitiveEquiv B.surface hc B.curves l
local notation "π" => OrbitSurface.projection l.group
local instance straightenedArcDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance straightenedArcFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- The same original open arc avoids the actual frontier cuffs used in
the augmented cut. Its endpoints remain on their old waists. -/
theorem moving_edge_actual_straightened_frontier_avoids_arc
    (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N)
    (c d b : B.curves.Primitive)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : B.surface.project (a 0) ∈ B.curves.trace c)
    (h₁ : B.surface.project (a ℓ) ∈ B.curves.trace d)
    (hN : N.support = B.curves.trace c ∪ B.curves.trace d ∪ (B.surface.project ∘ a) '' Icc 0 ℓ)
    (hbc : Disjoint (B.curves.trace c) (B.curves.trace b))
    (hbd : Disjoint (B.curves.trace d) (B.curves.trace b))
    (hb : b ∈ essentialGeodesics B N D C hc (sourceLoopStraightening B hc l)) :
    Disjoint ((B.surface.project ∘ a) '' Ioo 0 ℓ) (B.curves.trace b) := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hb
  let f := essentialFrontier B N D C k
  have hClass : (primitiveLoop B b).UnorientedFreelyHomotopic f := by
    simpa only [hk] using straightenedLoop_class B hc (sourceLoopStraightening B hc l)
      (essentialFrontier B N D C) (essentialFrontier_simple B N D C)
      (essentialFrontier_positive B N D C) k
  let u := axisToSL B.surface l (B.curves.representative b)
  have hPull := mapLoop_unoriented (E).symm hClass
  rw [pull_source_primitiveLoop] at hPull
  have hEq : Classes.classOf l.group (Classes.representative l.group (e b)) =
      Classes.classOf l.group u := by
    rw [Classes.class_representative]
    rfl
  have hRep := (FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group
    (Classes.representative l.group (e b)) u).mpr hEq
  have hHom := ClosedLoop.unoriented_trans hRep hPull
  have hIm (g : B.curves.Primitive) : E '' Classes.trace l.group (e g) = B.curves.trace g :=
    primitiveEquiv_trace B.surface hc B.curves l g
  have hArc : E '' ((π ∘ a) '' Icc 0 ℓ) = (B.surface.project ∘ a) '' Icc 0 ℓ := by
    rw [Set.image_image]
    congr 1
  have hFront : Disjoint f.trace N.support := frontierCycle_disjoint_support B N D C k.val
  have hDis : Disjoint (mapLoop (E).symm f).trace
      (Classes.trace l.group (e c) ∪ Classes.trace l.group (e d) ∪ (π ∘ a) '' Icc 0 ℓ) := by
    rw [mapLoop_trace]
    apply (Set.disjoint_image_iff (E).injective).mp
    rw [Set.image_image, Set.image_union, Set.image_union, hIm, hIm, hArc, ← hN]
    simpa only [IsometryEquiv.apply_symm_apply, Set.image_id'] using hFront
  have hdc : Disjoint (Classes.trace l.group (e c)) (Classes.trace l.group (e b)) :=
    (Set.disjoint_image_iff (E).injective).mp (by rwa [hIm,hIm])
  have hdd : Disjoint (Classes.trace l.group (e d)) (Classes.trace l.group (e b)) :=
    (Set.disjoint_image_iff (E).injective).mp (by rwa [hIm,hIm])
  have hTrace (t : ℝ) (γ : B.curves.Primitive)
      (ht : B.surface.project (a t) ∈ B.curves.trace γ) : π (a t) ∈ Classes.trace l.group (e γ) := by
    rw [← hIm, ← sourceIsometry_projection B.surface hc l (a t)] at ht
    exact (E).injective.mem_set_image.mp ht
  have hAvoid := moving_edge_arc_avoids_straightened_frontier l.group (e b) (e c) (e d)
    (mapLoop (E).symm f) hHom a ha ℓ hℓ
    (hTrace 0 c h₀) (hTrace ℓ d h₁) hdc hdd hDis
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ h
  exact hAvoid t ht (hTrace t b h)

end WP.V5.Stage1.LeafNeighborhood
