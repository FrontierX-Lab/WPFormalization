import Papers.WP.Proof.Local.GenuineCutModuli.Relabelling
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalMarkedData
import Papers.WP.Proof.Topology.ActualMarkedCoreCircleLabels

/-! The actual native cusp and half-side labels are exactly the two
incidence fibres of the original cut descriptor. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External

variable {n r : ℕ} {D E : MulticurveCutData n r}

def descriptorCuspFiberEquiv (a : MulticurveCutData.Isomorphism D E) (c : Fin D.components) :
    {i : Fin n // D.cuspVertex i = c} ≃ {i : Fin n // E.cuspVertex i = a.vertexEquiv c} where
  toFun i := ⟨i.val,(a.cusp_eq i.val).symm.trans (congrArg a.vertexEquiv i.property)⟩
  invFun i := ⟨i.val,a.vertexEquiv.injective ((a.cusp_eq i.val).trans i.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same finite side permutation occurs in the literal descriptor and
in the boundary gluing labels. -/
def descriptorSidePermutation (a : MulticurveCutData.Isomorphism D E) (e : Fin r) :
    Equiv.Perm (Fin 2) where
  toFun j := if a.flip e then j.rev else j
  invFun j := if a.flip e then j.rev else j
  left_inv j := by by_cases he : a.flip e = true <;> simp [he]
  right_inv j := by by_cases he : a.flip e = true <;> simp [he]

theorem descriptorSidePermutation_involution (a : MulticurveCutData.Isomorphism D E) (e : Fin r) :
    Involutive (descriptorSidePermutation a e) :=
  (descriptorSidePermutation a e).left_inv

def descriptorHalfSideFiberEquiv (a : MulticurveCutData.Isomorphism D E) (c : Fin D.components) :
    {i : Fin r × Fin 2 // D.edgeVertex i = c} ≃
      {i : Fin r × Fin 2 // E.edgeVertex i = a.vertexEquiv c} where
  toFun i := ⟨(i.val.1,descriptorSidePermutation a i.val.1 i.val.2),by
    have h := a.edge_eq i.val.1 i.val.2
    change a.vertexEquiv (D.edgeVertex i.val) =
      E.edgeVertex (i.val.1,descriptorSidePermutation a i.val.1 i.val.2) at h
    exact h.symm.trans (congrArg a.vertexEquiv i.property)⟩
  invFun i := ⟨(i.val.1,descriptorSidePermutation a i.val.1 i.val.2),by
    apply a.vertexEquiv.injective
    have h := a.edge_eq i.val.1 (descriptorSidePermutation a i.val.1 i.val.2)
    change a.vertexEquiv (D.edgeVertex (i.val.1,descriptorSidePermutation a i.val.1 i.val.2)) =
      E.edgeVertex (i.val.1,descriptorSidePermutation a i.val.1
        (descriptorSidePermutation a i.val.1 i.val.2)) at h
    rw [descriptorSidePermutation_involution] at h
    exact h.trans i.property⟩
  left_inv i := Subtype.ext (Prod.ext rfl (descriptorSidePermutation_involution a i.val.1 i.val.2))
  right_inv i := Subtype.ext (Prod.ext rfl (descriptorSidePermutation_involution a i.val.1 i.val.2))

/-- The original boundary transport is bijective, with the literal cusp
labels fixed and the exact original per-edge side flips. -/
def descriptorBoundaryEquiv (a : MulticurveCutData.Isomorphism D E) (c : Fin D.components) :
    D.Boundary c ≃ E.Boundary (a.vertexEquiv c) :=
  Equiv.sumCongr (descriptorCuspFiberEquiv a c) (descriptorHalfSideFiberEquiv a c)

theorem descriptorBoundaryEquiv_apply (a : MulticurveCutData.Isomorphism D E)
    (c : Fin D.components) (i : D.Boundary c) :
    descriptorBoundaryEquiv a c i = boundaryMap D a c i := by
  cases i <;> rfl

theorem descriptor_boundaryCount_eq (a : MulticurveCutData.Isomorphism D E)
    (c : Fin D.components) : E.boundaryCount (a.vertexEquiv c) = D.boundaryCount c :=
  (Fintype.card_congr (descriptorBoundaryEquiv a c)).symm

end WP.V5.GenuineChildCut

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.Geometry.HyperbolicCusps WP.External
open PrimitiveAxisBridge ConvexDomain GlobalFactory PhysicalCuspLabels IntrinsicBoundary
open WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "a" c:max => (componentEquiv Δ κ hi hs hd hf β).symm c
local notation "z" c:max => GlobalFactory.lift Δ F (a c)
local notation "C" c:max => pieceDomain Δ F (z c)
local notation "Γ" c:max => pieceGroup Δ F (z c)
local notation "phys" c:max => physicalIndex Δ F (z c) (lift_mem Δ F (a c)) hf hS hD

/-- The source cut catalogue gives exactly the signed half-side fibre of
each true chamber, with its actual physical boundary component. -/
def nativeMarkedPhysicalHalfSideEquiv (c : Fin (D).components) :
    ConnectedComponents (boundary (Γ c) (C c)) ≃ {e : Fin r × Fin 2 // (D).edgeVertex e = c} :=
  (phys c).symm.trans (halfSideEquiv Δ κ hi hs hd hf β c)

/-- The independently supplied original cusp marking gives exactly the
same descriptor's cusp fibre in the true chamber. -/
def nativeMarkedCuspFiberEquiv (c : Fin (D).components) :
    ParabolicCuspClass (Γ c) ≃ {i : Fin n // (D).cuspVertex i = c} :=
  (intrinsicCuspIndex Δ F hS hD hf (a c)).symm.trans (cuspEquiv Δ κ hi hs hd hf β c)

/-- No extra label is introduced in the change from the native marked
compact boundary to the original descriptor incidence object. -/
def nativeMarkedBoundaryDescriptorEquiv (c : Fin (D).components) :
    markedIndex Δ F (z c) ≃ (D).Boundary c :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c)
    (nativeMarkedPhysicalHalfSideEquiv Δ κ hi hs hd hf β c))

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
