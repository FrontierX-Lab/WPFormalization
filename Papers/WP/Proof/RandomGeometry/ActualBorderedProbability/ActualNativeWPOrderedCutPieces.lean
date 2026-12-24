import Papers.WP.Proof.Local.GenuineCutModuli.OriginalDescriptorLabels
import Papers.WP.Proof.Local.CoreSL.CoreBoundary

/-! The actual open components of a native ordered cut carry the original
cusp and boundary labels after transport to the chosen cut representative. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicCusps

open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

def cutTupleComplement (B : BorderedGeometry.{0, 0}) {r : ℕ}
    (κ : Fin r → B.curves.Primitive) : Set B.surface.Point :=
  {p | ∀ i, p ∉ B.curves.trace (κ i)}

/-- Physical pieces with the labelled cut readout after a vertex and
half-side relabelling. Region and boundary refer to the same pieces. -/
structure ActualCutPieces {n r : ℕ} (B : BorderedGeometry.{0, 0})
    (κ : Fin r → B.curves.Primitive) (E : MulticurveCutData n r) where
  piece : Fin E.components → IntrinsicPiece B
  componentEquiv : ConnectedComponents (cutTupleComplement B κ) ≃ Fin E.components
  image_eq : ∀ c, (piece c).point '' intrinsicInterior (piece c).model =
    {p | ∃ hp : p ∈ cutTupleComplement B κ, componentEquiv (ConnectedComponents.mk ⟨p,hp⟩) = c}
  genus_eq : ∀ c, (piece c).model.genus = E.genus c
  cuspEquiv : ∀ c, Fin (piece c).model.cusps ≃ {j : Fin n // E.cuspVertex j = c}
  halfSideEquiv : ∀ c, Fin (piece c).model.boundaries ≃
    {e : Fin r × Fin 2 // E.edgeVertex e = c}
  boundary_eq : ∀ c j, (piece c).primitiveProjection ((piece c).boundary.curve j) =
    κ (halfSideEquiv c j).val.1
  region : ∀ c, IntrinsicRegionData B (piece c)
  boundary : ∀ c, IntrinsicBoundaryData B (piece c)

private theorem cutTupleComplement_eq_native (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) {r : ℕ} (κ : Fin r → Classes.Primitive Δ) :
    cutTupleComplement (CompleteFiniteType.completeBorderedGeometry Δ hf) κ =
      FiniteCut.GlobalFactory.complement Δ (orderedCut Δ κ) := by
  classical
  ext p
  change (∀ i, p ∉ Classes.trace Δ (κ i)) ↔ ¬ ∃ c ∈ orderedCut Δ κ, p ∈ Classes.trace Δ c
  simp only [orderedCut,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ha ⟨c,⟨i,rfl⟩,hc⟩
    exact ha i hc
  · intro ha i hi
    exact ha ⟨κ i,⟨i,rfl⟩,hi⟩

set_option maxHeartbeats 850000 in
-- Dependent native component and boundary catalogues are reduced here together.
/-- The genuine cut complements and physical pieces in a prescribed
isomorphic catalogue, with the literal original edge and cusp labels. -/
def nativeActualCutPieces (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) {n r : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
    (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (E : MulticurveCutData n r) (iso : (cutData Δ κ hi hs hd hf β).Isomorphism E) :
    ActualCutPieces (CompleteFiniteType.completeBorderedGeometry Δ hf) κ E := by
  let B := CompleteFiniteType.completeBorderedGeometry Δ hf
  let D := cutData Δ κ hi hs hd hf β
  let v := iso.vertexEquiv
  let p (c : Fin D.components) := pieceAt Δ κ hi hs hd hf β c
  let e := componentEquiv Δ κ hi hs hd hf β
  let d : cutTupleComplement B κ ≃ₜ
      FiniteCut.GlobalFactory.complement Δ (orderedCut Δ κ) :=
    Homeomorph.setCongr (cutTupleComplement_eq_native Δ hf κ)
  refine {
    piece := fun c => p (v.symm c)
    componentEquiv := (WP.V5.Local.CoreSL.componentEquiv d).trans (e.trans v)
    image_eq := ?_
    genus_eq := ?_
    cuspEquiv := ?_
    halfSideEquiv := ?_
    boundary_eq := ?_
    region := fun c => regionAt Δ κ hi hs hd hf β (v.symm c)
    boundary := fun c => boundaryDataAt Δ κ hi hs hd hf β (v.symm c)
  }
  · intro c
    rw [show p (v.symm c) = pieceAt Δ κ hi hs hd hf β (v.symm c) by rfl,pieceAt_image]
    ext x
    change (∃ hx : x ∈ FiniteCut.GlobalFactory.complement Δ (orderedCut Δ κ),
        e (ConnectedComponents.mk ⟨x,hx⟩) = v.symm c) ↔
      ∃ hx : x ∈ cutTupleComplement B κ, v (e (ConnectedComponents.mk (d ⟨x,hx⟩))) = c
    constructor
    · rintro ⟨hx,hxIndex⟩
      exact ⟨(cutTupleComplement_eq_native Δ hf κ).symm ▸ hx,v.eq_symm_apply.mp hxIndex⟩
    · rintro ⟨hx,hxIndex⟩
      exact ⟨cutTupleComplement_eq_native Δ hf κ ▸ hx,v.eq_symm_apply.mpr hxIndex⟩
  · intro c
    calc
      (p (v.symm c)).model.genus = D.genus (v.symm c) := rfl
      _ = E.genus (v (v.symm c)) := (iso.genus_eq (v.symm c)).symm
      _ = E.genus c := congrArg E.genus (v.apply_symm_apply c)
  · intro c
    exact (cuspEquiv Δ κ hi hs hd hf β (v.symm c)).trans
      ((descriptorCuspFiberEquiv iso (v.symm c)).trans
        (Equiv.subtypeEquivRight fun j => by rw [Equiv.apply_symm_apply]))
  · intro c
    exact (halfSideEquiv Δ κ hi hs hd hf β (v.symm c)).trans
      ((descriptorHalfSideFiberEquiv iso (v.symm c)).trans
        (Equiv.subtypeEquivRight fun j => by rw [Equiv.apply_symm_apply]))
  · intro c j
    exact boundary_eq Δ κ hi hs hd hf β (v.symm c) j


end WP.V5.GenuineChildCut
