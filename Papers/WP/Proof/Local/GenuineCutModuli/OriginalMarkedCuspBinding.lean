import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedChamberAngularComparison
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspTails

/-! The intrinsic cusp labels of a marked chamber remain those of the
original complete quotient on its actual closed cusp regions. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function Filter _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.V5.Local.FN WP.Topology WP.Geometry.HyperbolicCusps PrimitiveAxisBridge ConvexDomain GlobalFactory PhysicalCuspLabels
open WP.Geometry.HyperbolicGaussBonnet WP.External WP.External.HyperbolicPacking
open WP.V5.GenuineChildCut WP.V5.Local.MarkedReference
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (η : Fin r → Classes.Primitive Λ) (ji : Injective η)
  (js : ∀ e, InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ (η e)).axis)
    (Ico 0 (Classes.length Λ (η e))))
  (jd : ∀ i j, i ≠ j → Disjoint (Classes.trace Λ (η i)) (Classes.trace Λ (η j)))
  (jf : OrbitSurface.area Λ univ ≠ ⊤) (γ : Fin n ≃ ParabolicCuspClass Λ)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "E" => cutData Λ η ji js jd jf γ
local notation "F" => orderedCut Δ κ
local notation "F'" => orderedCut Λ η
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "hS'" => orderedCut_simple Λ η js
local notation "hD'" => orderedCut_disjoint Λ η jd
local notation "a" c:max => (componentEquiv Δ κ hi hs hd hf β).symm c
local notation "a'" c:max => (componentEquiv Λ η ji js jd jf γ).symm c
local notation "z" c:max => GlobalFactory.lift Δ F (a c)
local notation "z'" c:max => GlobalFactory.lift Λ F' (a' c)
local notation "hz" c:max => lift_mem Δ F (a c)
local notation "hz'" c:max => lift_mem Λ F' (a' c)
local notation "C" c:max => pieceDomain Δ F (z c)
local notation "C'" c:max => pieceDomain Λ F' (z' c)
local notation "Γ" c:max => pieceGroup Δ F (z c)
local notation "Γ'" c:max => pieceGroup Λ F' (z' c)
local notation "J" c:max => markedIndex Δ F (z c)
local notation "J'" c:max => markedIndex Λ F' (z' c)
local notation "P" c:max => ConnectedComponents (boundary (Γ c) (C c))
local notation "P'" c:max => ConnectedComponents (boundary (Γ' c) (C' c))
local notation "L" c:max => physicalPeriod Δ F hS hD (z c) (hz c)
local notation "L'" c:max => physicalPeriod Λ F' hS' hD' (z' c) (hz' c)
local notation "T" c:max => actualTargetClosedCylinderEnds Δ F hS hD (z c) (hz c)
local notation "T'" c:max => actualTargetClosedCylinderEnds Λ F' hS' hD' (z' c) (hz' c)
local notation "X" c:max => Space (Γ c) (C c)
local notation "X'" c:max => Space (Γ' c) (C' c)
local notation "χ" c:max => (fun k : P c => fun t : AddCircle ((L c) k) =>
  (physicalCircle Δ F hS hD (z c) (hz c) k t).val.val)
local notation "χ'" c:max => (fun k : P' c => fun t : AddCircle ((L' c) k) =>
  (physicalCircle Λ F' hS' hD' (z' c) (hz' c) k t).val.val)

/-- The literal ambient parabolic class of each marked native cusp is
the one at the original labelled ambient index. -/
theorem native_marked_cusp_class_of_label (c : Fin (D).components) (i : ParabolicCuspClass (Γ c)) :
    β (nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c i).val =
      finiteCutCuspClassMap Δ F (z c) (hz c) i := by
  have h := markedIntrinsicCuspEquiv_forward Δ F hS hD hf β (a c)
    ((intrinsicCuspIndex Δ F hS hD hf (a c)).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- A designated cusp label in the two native pieces of a descriptor
isomorphism carries exactly the same original marked label to either
complete ambient quotient. -/
theorem native_marked_cusp_comparison_same_ambient_label
    (b : MulticurveCutData.Isomorphism D E) (c : Fin (D).components) (i : ParabolicCuspClass (Γ c)) :
    (nativeMarkedCuspFiberEquiv Λ η ji js jd jf γ (b.vertexEquiv c)
      (nativeMarkedCuspComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c i)).val =
      (nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c i).val := by
  let d := b.vertexEquiv c
  change ((nativeMarkedCuspFiberEquiv Λ η ji js jd jf γ d)
    ((nativeMarkedCuspFiberEquiv Λ η ji js jd jf γ d).symm
      (descriptorCuspFiberEquiv b c (nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c i)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The full actual closed tail of a marked chamber projects into the
same genuine closed cusp region of the original ambient quotient. -/
theorem native_marked_cusp_closed_tail_ambient (c : Fin (D).components) (i : ParabolicCuspClass (Γ c)) :
    ambientMap Δ F (z c) '' (T c).ends (.inr i) ⊆
      closure (cuspClassRegionAt Δ (finiteCutCoreDepth Δ F (z c) (hz c))
        (β (nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c i).val)) := by
  rw [native_marked_cusp_class_of_label Δ κ hi hs hd hf β c]
  change ambientMap Δ F (z c) ''
    closure (cuspClassRegionAt (Γ c) (finiteCutCoreDepth Δ F (z c) (hz c)) i) ⊆ _
  rw [← finiteCutCuspRegion_ambient Δ F (z c) (hz c)]
  exact image_closure_subset_closure_image (ambientMap_continuous Δ F (z c))

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
