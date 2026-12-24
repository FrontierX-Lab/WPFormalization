import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualNativeWPOrderedCutPieces
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedChamberRealization

/-! Read the Euler number with the literal old and half-side indices. -/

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

def orderedVertexEuler {m s : ℕ} (D : MulticurveCutData m s) (v : Fin D.components) : ℤ :=
  2 - 2 * (D.genus v : ℤ) - D.boundaryCount v

universe u v
theorem ordered_vertex_euler_model (c : Fin E.components) (B : BorderedGeometry.{u, v})
    (hg : B.genus = E.genus c) (ec : Fin B.cusps ≃ {i : Fin n // E.cuspVertex i = c})
    (eb : Fin B.boundaries ≃ {i : Fin r × Fin 2 // E.edgeVertex i = c}) :
    orderedVertexEuler E c = 2 - 2 * (B.genus : ℤ) - B.cusps - B.boundaries := by
  have hb : B.cusps + B.boundaries = E.boundaryCount c := by
    have h := Fintype.card_congr (Equiv.sumCongr ec eb)
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
    exact h
  unfold orderedVertexEuler
  rw [← hb,hg,Nat.cast_add]
  omega

open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

theorem native_vertex_euler_model {S : QuotientSurface.{u}} {M : Set S.Point}
    (c : Fin (cutData Δ κ hi hs hd hf β).components) :
    let K := orderedCut Δ κ
    let α := componentEquiv Δ κ hi hs hd hf β
    let w := GlobalFactory.lift Δ K (α.symm c)
    realizesChamber S M (pieceGroup Δ K w) →
      realizedEuler S M (orderedVertexEuler (cutData Δ κ hi hs hd hf β) c) := by
  intro K α w h
  rw [ordered_vertex_euler_model _ _ (pieceAt Δ κ hi hs hd hf β c).model
    (pieceAt_genus Δ κ hi hs hd hf β c) (cuspEquiv Δ κ hi hs hd hf β c)
    (halfSideEquiv Δ κ hi hs hd hf β c)]
  exact ⟨Δ,inferInstance,inferInstance,K,hf,orderedCut_simple Δ κ hs,orderedCut_disjoint Δ κ hd,
    w,lift_mem Δ K (α.symm c),h,OriginalBD.geometricGenus_euler Δ K w (lift_mem Δ K (α.symm c))
      hf (orderedCut_simple Δ κ hs) (orderedCut_disjoint Δ κ hd)⟩

end WP.V5.GenuineChildCut
