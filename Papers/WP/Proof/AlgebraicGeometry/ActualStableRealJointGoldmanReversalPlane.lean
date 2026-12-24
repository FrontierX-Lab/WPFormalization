import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalSew

/-! Global reversal of the projected axes with an actual equivariant plane lift. -/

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

theorem reversal_axes (e : Fin r) (t : ℝ) :
    H₀ (π ((Classes.representative Δ (κ e)).axis t)) =
      π ((Classes.representative Δ (κ e)).axis (-t)) := by
  have h := reversal_ambient Δ κ hi hs hd hf β r₀ (s e 0 (t : AddCircle (ell e)))
  rw [reversal_side,← AddCircle.coe_neg,side_ambient_real,side_ambient_real] at h
  exact h

theorem reversal_agrees (c : W) (y : ℍ) (hy : y ∈ cutComponent Δ F (z c)) :
    H₀ (π y) = π ((r₀ c).plane y) := by
  let p := restrictedProjection (Γ c) (C c) ⟨y,subset_closure hy⟩
  have he := reversal_ambient Δ κ hi hs hd hf β r₀ (⟨c,p⟩ : S)
  change H₀ (π y) = ambientMap Δ F (z c) ((r₀ c).f p).val at he
  have hP : OrbitSurface.projection (Γ c) ((r₀ c).plane y) = ((r₀ c).f p).val :=
    (r₀ c).projection ⟨y,subset_closure hy⟩
  rw [he,← hP,ambientMap_project]

theorem reversal_plane :
    ∃ (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Δ), IsotopicToIdentity (G.trans vertical) ∧
      (∀ y, π (G y) = H₀ (π y)) ∧
      (∀ (δ : Δ) y, G (δ • y) = M δ • G y) := by
  obtain ⟨c,_⟩ := componentSupport_cover Δ κ hi hs hd hf β UpperHalfPlane.I
  let t := r₀ c
  have hg : ∀ᶠ y in 𝓝 t.x, π (vertical (t.base • y)) = H₀ (π y) := by
    filter_upwards [t.germ, (cutComponent_open Δ F (z c)).mem_nhds t.inside] with y hy h
    rw [← hy]
    exact (reversal_agrees Δ κ hi hs hd hf β r₀ c y h).symm
  obtain ⟨G,M,hI,_,hG,hM⟩ := mirror_lift_of_germ Δ Δ H₀ t.base t.x hg
  exact ⟨G,M,hI,hG,hM⟩

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
