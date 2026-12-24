import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalSide

/-! The reversal on a specified native vertex with its exact lifted and labelled maps. -/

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

structure ReverseVertex (c : W) where
  f : X c ≃ₜ X c
  plane : ℍ ≃ₜ ℍ
  group : (Γ c) ≃* (Γ c)
  rate : P c → ℤ
  base : PSL2
  x : ℍ
  opposite : IsotopicToIdentity (plane.trans vertical)
  inside : x ∈ cutComponent Δ F (z c)
  germ : ∀ᶠ y in 𝓝 x, plane y = vertical (base • y)
  openMap : MapsTo plane (cutComponent Δ F (z c)) (cutComponent Δ F (z c))
  projection : ∀ p : C c, OrbitSurface.projection (Γ c) (plane p.val) =
    (f (restrictedProjection (Γ c) (C c) p)).val
  equivariance : ∀ (b : Γ c) y, plane (b • y) = group b • plane y
  cusp : ∀ i : ParabolicCuspClass (Γ c), ∃ r₀ : ℝ, ∀ p : (T c).ends (.inr i),
    r₀ ≤ (((T c).chart (.inr i)) p).1.val →
    ∃ (hp : p.val ∈ imageDomain (Γ c) (C c)) (q : (T c).ends (.inr i)),
      q.val = (f ⟨p.val,hp⟩).val ∧
        (((T c).chart (.inr i)) q).1 = (((T c).chart (.inr i)) p).1
  unit : ∀ k, rate k = 1 ∨ rate k = -1
  angle : ∀ (k : P c) (t : AddCircle ((L c) k)), f ((χ c) k t) =
    (χ c) k (AddCircle.homeomorphAddCircle ((L c) k) ((L c) k)
      (physicalPeriod_pos Δ F hS hD (z c) (hz c) k).ne'
      (physicalPeriod_pos Δ F hS hD (z c) (hz c) k).ne' (rate k • t))

local notation "R" c:max => ReverseVertex Δ κ hi hs hd hf β c
local notation "Revs" => (∀ c, R c)

theorem reversed_vertex (c : W)
    {R₀ : CofiniteSurfaceGroup} {P₀ : PeripheralSystem R₀.val ((D).boundaryCount c)}
    (Q₀ : ReferencePants R₀ P₀ ((D).genus c)) : Nonempty (R c) := by
  let G := classicalLift (Deck R₀.val) R₀.val.property.2
  let := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let := classicalLift_free (Deck R₀.val) R₀.val.property.2
  let hG := actual_reference_native_finite_area R₀ G
  obtain ⟨d,hPos,hSmall,⟨p⟩⟩ := native_reference_standard_pair_of_pants Q₀
  obtain ⟨q⟩ := native_marked_standard_pair Δ κ hi hs hd hf β c
  have hv : 1 ≤ (D).genus c ∨ 1 ≤ (D).boundaryCount c := by
    have st := Q₀.stable
    unfold WP.Stable at st
    omega
  obtain ⟨f,H,E,q,b,x,hO,hx,hg,hm,hp,he,hc,hu,ha⟩ :=
    reversed_lift G.group hG d hPos hSmall Δ F hS hD (z c) (hz c) hf p q hv
  exact ⟨⟨f,H,E,q,b,x,hO,hx,hg,hm,hp,he,hc,hu,ha⟩⟩

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
