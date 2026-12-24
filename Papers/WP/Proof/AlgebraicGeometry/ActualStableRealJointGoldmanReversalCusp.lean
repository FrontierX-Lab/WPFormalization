import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNegativeCusp

/-! Lifting labelled deep cusps of the reversal through the actual chamber inclusion. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

open MarkedCut OppositeRegluing GlobalFactory IntrinsicBoundary
open WP.Geometry.HyperbolicGaussBonnet WP.External WP.External.HyperbolicPacking
open WP.V5.GenuineChildCut WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift

variable (Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "a" c:max => (componentEquiv Δ κ hi hs hd hf β).symm c
local notation "z" c:max => GlobalFactory.lift Δ F (a c)
local notation "hz" c:max => lift_mem Δ F (a c)
local notation "C" c:max => pieceDomain Δ F (z c)
local notation "Γ" c:max => pieceGroup Δ F (z c)
local notation "J" c:max => markedIndex Δ F (z c)
local notation "P" c:max => ConnectedComponents (boundary (Γ c) (C c))
local notation "L" c:max => physicalPeriod Δ F hS hD (z c) (hz c)
local notation "T" c:max => actualTargetClosedCylinderEnds Δ F hS hD (z c) (hz c)
local notation "X" c:max => Space (Γ c) (C c)
local notation "χ" c:max => (fun k : P c => fun t : AddCircle ((L c) k) =>
  (physicalCircle Δ F hS hD (z c) (hz c) k t).val.val)

local notation "S" => Pieces Δ κ hi hs hd hf β
local notation "s" => side Δ κ hi hs hd hf β
local notation "a₀" e:max j:max => sideIndex Δ κ hi hs hd hf β e j
local notation "q₀" e:max j:max => physicalIndex Δ F (z (a₀ e j)) (hz (a₀ e j)) hf hS hD
  (sideBoundaryIndex Δ κ hi hs hd hf β e j)
local notation "ell" e:max => Classes.length Δ (κ e)
local notation "π" => OrbitSurface.projection Δ
local notation "W" => Fin (D).components
local notation "R" c:max => ReverseVertex Δ κ hi hs hd hf β c
local notation "Revs" => (∀ c, R c)

variable (r₀ : ∀ c, ReverseVertex Δ κ hi hs hd hf β c)

local notation "H₀" => reversal_surface Δ κ hi hs hd hf β r₀


theorem reversal_cusp_local (c : W) (i : ParabolicCuspClass (Γ c)) :
    ∃ δ : Γ c, (r₀ c).group (positiveCuspPrimitive (Γ c) i) =
      δ * (positiveCuspPrimitive (Γ c) i)⁻¹ * δ⁻¹ := by
  let t := r₀ c
  let a₁ := finiteCutCoreDepth Δ F (z c) (hz c)
  let hA := finiteCutCoreDepth_pos Δ F (z c) (hz c)
  let hA' := finiteCutCoreDepth_lt_quarter Δ F (z c) (hz c)
  let H := originalSLOrbitHomeomorph (Γ c) (Γ c) t.plane t.group t.equivariance
  have hG (y : ℍ) : OrbitSurface.projection (Γ c) (t.plane y) =
      H (OrbitSurface.projection (Γ c) y) :=
    (originalSLOrbitHomeomorph_projection (Γ c) (Γ c) t.plane t.group t.equivariance y).symm
  have hBody (p : X c) : H p.val = (t.f p).val := by
    obtain ⟨y,hy,hyEq⟩ := p.property
    have hP : restrictedProjection (Γ c) (C c) ⟨y,hy⟩ = p := Subtype.ext hyEq
    rw [← hyEq,← hG,t.projection ⟨y,hy⟩,hP]
  obtain ⟨r₁,hr⟩ := t.cusp i
  apply original_cusp_negative_primitive_conjugacy (Γ c) (Γ c)
    a₁ hA hA' i a₁ hA hA' i H t.plane t.group t.opposite hG t.equivariance
    (max r₁ 0) (le_max_right _ _)
  intro _ _ p hp
  obtain ⟨hpC,q,hq,hr⟩ := hr p ((le_max_left _ _).trans hp)
  exact ⟨q,hq.trans (hBody ⟨p.val,hpC⟩).symm,hr⟩

theorem reversal_cusp (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Δ)
    (hp : ∀ y, π (G y) = H₀ (π y)) (he : ∀ (δ : Δ) y, G (δ • y) = M δ • G y) (i : Fin n) :
    ∃ ξ : Δ, M (positiveCuspPrimitive Δ (β i)) = ξ * (positiveCuspPrimitive Δ (β i))⁻¹ * ξ⁻¹ := by
  let c := (D).cuspVertex i
  let t := r₀ c
  let u := nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c
  let i₀ := u.symm ⟨i,rfl⟩
  have hI : (u i₀).val = i := congrArg Subtype.val (u.apply_symm_apply ⟨i,rfl⟩)
  have hClass : finiteCutCuspClassMap Δ F (z c) (hz c) i₀ = β i :=
    (native_marked_cusp_class_of_label Δ κ hi hs hd hf β c i₀).symm.trans (congrArg β hI)
  have hAmb (y : ℍ) (hy : y ∈ cutComponent Δ F (z c)) : π (G y) = π (t.plane y) :=
    (hp y).trans (reversal_agrees Δ κ hi hs hd hf β r₀ c y hy)
  obtain ⟨δ,hδ⟩ := original_ambient_chamber_deck_conjugacy Δ Δ F (z c) (hz c) (Γ c)
    (pieceGroup_le Δ F (z c)) G t.plane M t.group he t.equivariance hAmb
  obtain ⟨α,hα⟩ := native_positive_cusp_ambient_conjugacy Δ F (z c) (hz c) i₀
  obtain ⟨η,hη⟩ := reversal_cusp_local Δ κ hi hs hd hf β r₀ c i₀
  rw [hClass] at hα
  let I₀ := Subgroup.inclusion (pieceGroup_le Δ F (z c))
  refine ⟨(M α)⁻¹ * δ * I₀ η * α,?_⟩
  have hEq : M (positiveCuspPrimitive Δ (β i)) =
      (M α)⁻¹ * M (I₀ (positiveCuspPrimitive (Γ c) i₀)) * M α := by
    rw [show I₀ (positiveCuspPrimitive (Γ c) i₀) = _ from hα,map_mul,map_mul,map_inv]
    group
  rw [hEq,hδ,hη,map_mul,map_mul,map_inv,map_inv,
    show I₀ (positiveCuspPrimitive (Γ c) i₀) = _ from hα]
  dsimp only [I₀]
  group

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
