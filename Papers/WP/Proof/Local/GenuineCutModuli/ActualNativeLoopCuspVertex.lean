import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualNativeWPOrderedCutPieces
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPeripheralLoopInChamber

/-! Identify a true labelled cusp in the actual native cut used for canonical WP geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.GenuineChildCut
open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicCusps
open WP.External.ShortFillingGeometry WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) {n r : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
    (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (E : MulticurveCutData n r) (iso : (cutData Δ κ hi hs hd hf β).Isomorphism E)

theorem native_cusp_vertex_of_realized_loop (j : Fin n)
    (a : primitiveParabolics Δ) (ha : β j = Quotient.mk (parabolicCuspSetoid Δ) a)
    (g : DeckIsometry) (hg : ∀ x : ℍ, g x = a.val • x) (c : Fin E.components) :
    let B := CompleteFiniteType.completeBorderedGeometry Δ hf
    let J := (nativeActualCutPieces Δ hf β κ hi hs hd E iso).piece c
    realizedDeckLoop B.surface (J.point '' intrinsicInterior J.model) g →
    E.cuspVertex j = c := by
  intro B J h
  obtain ⟨K,hK,hM,z,hz,hgz⟩ := h
  let F := orderedCut Δ κ
  let e := componentEquiv Δ κ hi hs hd hf β
  have hread (y : ℍ) (hy : y ∈ K) :
      ∃ h : y ∈ cutOpen Δ F, e (factoryVertex Δ F y h) = iso.vertexEquiv.symm c := by
    have h := hM hy
    change OrbitSurface.projection Δ y ∈
      (pieceAt Δ κ hi hs hd hf β (iso.vertexEquiv.symm c)).point ''
        intrinsicInterior (pieceAt Δ κ hi hs hd hf β (iso.vertexEquiv.symm c)).model at h
    rw [pieceAt_image] at h
    exact h
  have hsub : K ⊆ cutOpen Δ F := fun y hy => (hread y hy).choose
  have hmem : K ⊆ cutComponent Δ F z := hK.isPreconnected.subset_connectedComponentIn hz hsub
  have hstab := mem_pieceStabilizer_of_point Δ F z a.val z (hmem hz)
    (show a.val • z ∈ cutComponent Δ F z by rw [← hg]; exact hmem hgz)
  obtain ⟨hz',he⟩ := hread z hz
  have hc := original_cuspVertex_of_mem_pieceGroup Δ F z hz' a
    (Subgroup.mem_map.mpr ⟨a.val,hstab,rfl⟩)
  rw [← iso.cusp_eq]
  change iso.vertexEquiv (e (GlobalFactory.cuspVertex Δ F (β j))) = _
  rw [ha,hc,he,Equiv.apply_symm_apply]

end WP.V5.GenuineChildCut
