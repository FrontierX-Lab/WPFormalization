import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalVertex

/-! The two sides of every edge are sewn by the very same circle reversal. -/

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


def reversal_pieces : S ≃ₜ S := by
  let e : S ≃ S := Equiv.sigmaCongr (Equiv.refl _) (fun c => (r₀ c).f.toEquiv)
  refine e.toHomeomorphOfContinuousOpen (continuous_sigma fun c => ?_)
    (isOpenMap_sigma.mpr fun c => ?_)
  · change Continuous (fun p : X c => (⟨c,(r₀ c).f p⟩ : S))
    exact continuous_sigmaMk.comp (r₀ c).f.continuous
  · change IsOpenMap (fun p : X c => (⟨c,(r₀ c).f p⟩ : S))
    exact isOpenMap_sigmaMk.comp (r₀ c).f.isOpenMap

theorem reversal_side (e : Fin r) (j : Fin 2) (p : AddCircle (ell e)) :
    reversal_pieces Δ κ hi hs hd hf β r₀ (s e j p) = s e j (-p) := by
  let t := r₀ (a₀ e j)
  let k := q₀ e j
  have hAng := marked_side_angle_from_native Δ Δ κ hi hs hd hf β κ hi hs hd hf β
    e j e j t.f (t.rate k) (t.angle k)
  have hn := negative_side Δ κ hi hs hd hf β e j t.f t.plane t.opposite t.openMap
    t.projection (t.rate k) (t.unit k) hAng
  change (⟨_,t.f (sidePoint Δ κ hi hs hd hf β e j p)⟩ : S) =
    ⟨_,sidePoint Δ κ hi hs hd hf β e j (-p)⟩
  obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective p
  rw [hAng,hn,← AddCircle.coe_zsmul, AddCircle.homeomorphAddCircle_apply_mk,
    inv_mul_cancel₀ (Classes.length_pos Δ (κ e)).ne', mul_one, neg_one_zsmul, AddCircle.coe_neg]

def reversal_surface : OrbitSurface Δ ≃ₜ OrbitSurface Δ :=
  actualRegluingTransport Δ Δ κ hi hs hd hf β κ hi hs hd hf β
    (reversal_pieces Δ κ hi hs hd hf β r₀) (Equiv.refl _) (fun _ => Equiv.refl _)
    (fun _ => Homeomorph.neg _) (reversal_side Δ κ hi hs hd hf β r₀)

theorem reversal_ambient (p : S) :
    reversal_surface Δ κ hi hs hd hf β r₀ (ambientPoint Δ κ hi hs hd hf β p) =
      ambientPoint Δ κ hi hs hd hf β (reversal_pieces Δ κ hi hs hd hf β r₀ p) :=
  actualRegluingTransport_ambientPoint Δ Δ κ hi hs hd hf β κ hi hs hd hf β
    (reversal_pieces Δ κ hi hs hd hf β r₀) (Equiv.refl _) (fun _ => Equiv.refl _)
    (fun _ => Homeomorph.neg _) (reversal_side Δ κ hi hs hd hf β r₀) p

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
