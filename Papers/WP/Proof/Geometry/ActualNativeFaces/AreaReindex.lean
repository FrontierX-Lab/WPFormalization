import Papers.WP.Proof.Geometry.ActualNativeFaces.CollarGerms
import Papers.WP.Proof.Geometry.JointCarrierArea.NativeRegionSum
import Papers.WP.Proof.Geometry.JointCarrierArea.ActualCutSum

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaces
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open StrongTrace TraceComponents

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃γ ∈ s,¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "J" => nativeGraph B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)


/-- The specific native fibre uses Foundation's unchanged general component
region on the literal same graph complement. -/
lemma graphFaceRegion_eq_openComponentRegion
    (c : graphFaces B hc l s z hz N hN hNon) :
    graphFaceRegion B hc l s z hz N hN hNon c=
      JointCarrierArea.openComponentRegion (nativeGraph B hc l s z hz N hN hNon)ᶜ c := rfl

/-- Foundation's genuine SAME-Q cycle area sum, reindexed by the actual
quotient-connected faces using the proved literal cycle/face dictionary.
No new nullity, measure-additivity or area estimate is assumed or reproved. -/
theorem native_area_eq_sum_actual_faces
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) :
    letI : Fintype (graphFaces B hc l s z hz N hN hNon) :=
      Fintype.ofEquiv (D.rotation.BoundaryCycle N)
        (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC)
    (Q).model.surface.area univ = ∑ c : graphFaces B hc l s z hz N hN hNon,
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) := by
  let _ : Fintype (graphFaces B hc l s z hz N hN hNon) :=
    Fintype.ofEquiv (D.rotation.BoundaryCycle N)
      (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC)
  calc
    (Q).model.surface.area univ = ∑ a : D.rotation.BoundaryCycle N,
        (Q).model.surface.area (tracePiece B hc l s z hz N hN hNon D hD hC a) :=
      JointCarrierArea.actual_support_area_eq_sum_tracePieces B hc l s z hz N hN hNon D hD hC
    _ = ∑ a : D.rotation.BoundaryCycle N,
        (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon
          (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC a)) := by
      apply Finset.sum_congr rfl
      intro a _ha
      rw [cycleFaceEquiv_apply,cycleComponent_region]
    _ = _ := (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).sum_comp
      (fun c : graphFaces B hc l s z hz N hN hNon =>
        (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c))

/-- The SAME native total area also has Foundation's original ambient
open-face sum. This is equality of areas, NOT an unproved bijection between
ambient open faces and native faces containing physical boundary circles. -/
theorem native_area_eq_tsum_ambient_open_faces :
    (Q).model.surface.area univ =
      ∑' c : ConnectedComponents
        {p : B.surface.Point // p ∈ ((Q).point '' intrinsicInterior (Q).model) \ carrier B s},
        B.surface.area (JointCarrierArea.openComponentRegion
          (((Q).point '' intrinsicInterior (Q).model) \ carrier B s) c) :=
  JointCarrierArea.support_area_eq_tsum_graph_regions B hc l s
    (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon)

/-- ONE actual strong RN supplies a complete finite native-face area sum
and the original directed-side weight identity. The unproved per-face area
inequality and any ambient/native component correspondence are absent. -/
theorem actual_native_face_area_and_side_dictionary
    (ha : ∀ a : N.Edge,∃ axis : ℝ → ℍ,Isometry axis ∧
      ∀ t,N.curve a t=B.surface.project (axis t)) :
    ∃ (D : NeighborhoodData N),
      ∃ (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model),
      ∃ (hC : SpineCollars D),
      (letI : Fintype (graphFaces B hc l s z hz N hN hNon) :=
          Fintype.ofEquiv (D.rotation.BoundaryCycle N)
            (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC);
        (Q).model.surface.area univ=∑ c : graphFaces B hc l s z hz N hN hNon,
          (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c)) ∧
      Nat.card (graphFaces B hc l s z hz N hN hNon) ≤ 2*Nat.card N.Edge ∧
      (letI : Fintype (graphFaces B hc l s z hz N hN hNon) :=
          Fintype.ofEquiv (D.rotation.BoundaryCycle N)
            (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC);
        (∑ c : graphFaces B hc l s z hz N hN hNon,
          ∑ d ∈ D.rotation.cycleDarts N
            ((cycleFaceEquiv B hc l s z hz N hN hNon D hD hC).symm c),
            (N.finish d.1-N.start d.1))=2*∑ e : N.Edge,(N.finish e-N.start e)) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N hN hNon ha
  exact ⟨D,hD,hC,native_area_eq_sum_actual_faces B hc l s z hz N hN hNon D hD hC,
    face_count_le_two_edges B hc l s z hz N hN hNon D hD hC,
    sum_actual_face_side_weights B hc l s z hz N hN hNon D hD hC (fun e=>N.finish e-N.start e)⟩

end WP.V5.Stage1.NativeFaces
