import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.RestrictedCover
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.LocalMobiusTransport

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LiteralCutTransplant
open Set Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.IsometricTransplant
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- Every inverse lifted local chart of the ACTUAL cut covering is one
constant actual SL deck action. This supplies the PDE chart prerequisite;
no local-isometry, derivative or residual conclusion is a premise. -/
theorem cutCoverHomeomorph_local_mobius (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U) :
    LocalMobiusInverse (FiniteCut.pieceGroup Δ F z) Δ (cutCoverHomeomorph Δ F z U hU hinj) := by
  intro w hw
  obtain ⟨p,hp,hep⟩ := hw
  obtain ⟨v,hv⟩ := OrbitSurface.projection_surjective (FiniteCut.pieceGroup Δ F z) p
  have hq : OrbitSurface.projection Δ w=OrbitSurface.projection Δ v := by
    rw [←FiniteCut.ambientMap_project Δ F z v,hv,hep]
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ w v).mp hq
  change (δ:SL(2,ℝ)) • w=v at hδ
  have hmem : OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ((δ:SL(2,ℝ)) • w)∈U := by
    rw [hδ,hv]
    exact hp
  have hc : Continuous (fun x : ℍ => OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)
      ((δ:SL(2,ℝ)) • x)) :=
    (OrbitSurface.continuous_projection _).comp (continuous_const_smul _)
  refine ⟨δ,?_⟩
  filter_upwards [(hU.preimage hc).mem_nhds hmem] with x hx
  refine ⟨hx,?_⟩
  rw [cutCoverHomeomorph_coe,FiniteCut.ambientMap_project]
  exact OrbitSurface.projection_smul Δ δ x

end WP.V5.Stage1.LiteralCutTransplant
