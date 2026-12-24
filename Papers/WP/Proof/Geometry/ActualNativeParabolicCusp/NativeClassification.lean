import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeEnd
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.ParabolicImage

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
open StrongTrace NativeFaces NativeFaceMetric CyclicMetric CyclicFaces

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

/-- OWN actual cusp classification: the real proper end supplies a true
primitive parabolic; cyclicity of the WHOLE face and the proved primitive
centralizer force equality. The same original deck then transports both
the actual component and its primitive generator to the selected lift.
No face group, holonomy, width, error or area conclusion is a premise. -/
theorem actual_cusp_region_primitive_parabolic
    (C : Set (Q).model.surface.Point) (hC : IsCuspFillingCylinder (Q).model C)
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' C) :
    ∃ δ : K, δ ≠ 1 ∧ |Matrix.trace (δ : SL(2,ℝ)).val| = 2 ∧
      (∀ η : K, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ) ∧
      MulAction.stabilizer K (connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' C)) x) =
        Subgroup.zpowers δ := by
  obtain ⟨⟨e⟩,f,E,hEC⟩ := hC
  have hC0 : IsCuspFillingCylinder (Q).model C := ⟨⟨e⟩,f,E,hEC⟩
  let p0 := E.map (Quot.mk loopCircleEndpoint (0:unitInterval),⟨0,by simp⟩)
  obtain ⟨x0,hx0⟩ := OrbitSurface.projection_surjective K (J p0)
  have hxE : OrbitSurface.projection K x0 ∈ J '' range E.map := by
    rw [hx0]
    exact ⟨p0,mem_range_self _,rfl⟩
  have hxC : OrbitSurface.projection K x0 ∈ J '' C := image_mono hEC hxE
  obtain ⟨δ,hδne,htr,hprim,hEnd⟩ := actual_native_end_parabolic B hc l s z hz N hN hNon C e f E hEC x0 hxE
  let H0 := MulAction.stabilizer K (connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' C)) x0)
  obtain ⟨g,hg⟩ := actual_cylindrical_region_stabilizer_eq_zpowers B hc l s z hz N hN hNon C (Or.inr hC0) x0 hxC
  let : IsCyclic H0 := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H0).mpr ⟨g,hg.symm⟩
  have hδEnd : δ ∈ MulAction.stabilizer K
      (connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' range E.map)) x0) := by
    rw [hEnd]
    exact Subgroup.mem_zpowers δ
  have hδH0 : δ ∈ H0 := component_stabilizer_mono K _ _ (image_mono hEC) x0 hxE hδEnd
  have hH0 := cyclic_subgroup_containing_primitive_parabolic_eq_zpowers K H0 δ hδH0 hδne htr hprim
  let : PathConnectedSpace (J '' C) := actual_cylindrical_region_pathConnected B hc l s z hz N hN hNon C (Or.inr hC0)
  obtain ⟨b,_hb,hconj⟩ := subregion_stabilizer_deck_conjugacy K (J '' C) x0 x hxC hx
  refine ⟨b*δ*b⁻¹,?_,?_,WP.Geometry.HyperbolicCusps.primitive_conjugate b δ hprim,?_⟩
  · intro he
    apply hδne
    apply (MulAut.conj b).injective
    change b*δ*b⁻¹ = (MulAut.conj b) 1
    rw [map_one]
    exact he
  · change |Matrix.trace (((b : SL(2,ℝ)) * (δ : SL(2,ℝ)) * (b : SL(2,ℝ))⁻¹)).val| = 2
    rwa [WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
  · rw [hconj]
    change H0.map (MulAut.conj b).toMonoidHom = _
    rw [hH0,MonoidHom.map_zpowers]
    rfl

end WP.V5.Stage1.NativeCusp
