import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedStandardPairs
import Papers.WP.Proof.Local.GenuineCutModuli.NativeOrientedAngularChamberData

/-! Compare the actual closed chambers named by each vertex of an
original descriptor isomorphism, using the original WP reference type. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4000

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


/-- The only labels used are the original marked ambient cusp slots. -/
def nativeMarkedCuspComparison (b : MulticurveCutData.Isomorphism D E)
    (c : Fin (D).components) : ParabolicCuspClass (Γ c) ≃ ParabolicCuspClass (Γ' (b.vertexEquiv c)) :=
  (nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c).trans
    ((descriptorCuspFiberEquiv b c).trans (nativeMarkedCuspFiberEquiv Λ η ji js jd jf γ (b.vertexEquiv c)).symm)

/-- The actual physical cuffs are transported by the indicated original
ordered edge and its prescribed original half-side permutation. -/
def nativeMarkedPhysicalComparison (b : MulticurveCutData.Isomorphism D E)
    (c : Fin (D).components) : P c ≃ P' (b.vertexEquiv c) :=
  (nativeMarkedPhysicalHalfSideEquiv Δ κ hi hs hd hf β c).trans
    ((descriptorHalfSideFiberEquiv b c).trans
      (nativeMarkedPhysicalHalfSideEquiv Λ η ji js jd jf γ (b.vertexEquiv c)).symm)

/-- Simultaneous comparison of all original marked compact boundary
circles, retaining the two classes of physical and parabolic labels. -/
def nativeMarkedBoundaryComparison (b : MulticurveCutData.Isomorphism D E)
    (c : Fin (D).components) : J c ≃ J' (b.vertexEquiv c) :=
  Equiv.sumCongr (nativeMarkedPhysicalComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c)
    (nativeMarkedCuspComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c)

/-- A vertex of an actual descriptor isomorphism gives a genuinely
oriented homeomorphism of both native chambers, exact signed angular
rescalings, and the prescribed true deep cusp correspondences. -/
theorem exists_native_marked_chamber_angular_comparison_of_reference_pants
    (b : MulticurveCutData.Isomorphism D E) (c : Fin (D).components)
    {R₀ : CofiniteSurfaceGroup} {P₀ : PeripheralSystem R₀.val ((D).boundaryCount c)}
    (Q₀ : ReferencePants R₀ P₀ ((D).genus c)) :
    NativeOrientedAngularChamberRadiusData Δ F hS hD (z c) (hz c)
      Λ F' hS' hD' (z' (b.vertexEquiv c)) (hz' (b.vertexEquiv c))
      (nativeMarkedBoundaryComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c)
      (nativeMarkedPhysicalComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c) := by
  let d := b.vertexEquiv c
  let θ := nativeMarkedBoundaryComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c
  let φ := nativeMarkedPhysicalComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c
  let ψ := nativeMarkedCuspComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c
  let G := classicalLift (Deck R₀.val) R₀.val.property.2
  let := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let := classicalLift_free (Deck R₀.val) R₀.val.property.2
  let hG := actual_reference_native_finite_area R₀ G
  obtain ⟨depth,hPos,hSmall,⟨p⟩⟩ := native_reference_standard_pair_of_pants Q₀
  obtain ⟨q⟩ := native_marked_standard_pair Δ κ hi hs hd hf β c
  obtain ⟨q'⟩ := native_marked_standard_pair Λ η ji js jd jf γ d
  have hq' : Nonempty (WP.Topology.StandardOrientable.PairModel (finiteCutCompactCore Λ F' (z' d) (hz' d))
      (markedCoreBoundary Λ F' hS' hD' (z' d) (hz' d) jf) ((D).genus c) ((D).boundaryCount c)) := by
    have hg : (E).genus d = (D).genus c := b.genus_eq c
    have hCount : (E).boundaryCount d = (D).boundaryCount c := descriptor_boundaryCount_eq b c
    simpa only [hg,hCount] using (Nonempty.intro q')
  obtain ⟨q'⟩ := hq'
  have hValid : 1 ≤ (D).genus c ∨ 1 ≤ (D).boundaryCount c := by
    have st := Q₀.stable
    unfold WP.Stable at st
    omega
  have hLabels : θ '' range (Sum.inr : ParabolicCuspClass (Γ c) → J c) =
      range (Sum.inr : ParabolicCuspClass (Γ' (b.vertexEquiv c)) → J' d) := by
    rw [← range_comp]
    change range (Sum.inr ∘ ψ) = _
    rw [range_comp,ψ.surjective.range_eq,image_univ]
  exact exists_native_oriented_angular_data_preserves_deep_radius G.group hG depth hPos hSmall
    Δ F hS hD (z c) (hz c) hf Λ F' hS' hD' (z' d) (hz' d) jf
    p q q' hValid θ hLabels φ (fun _ => rfl)

universe u v w
variable {P₀ : WP.PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}

/-- A vertex of an actual descriptor isomorphism gives a genuinely
oriented homeomorphism of both native chambers, exact signed angular
rescalings, and the prescribed true deep cusp correspondences. -/
theorem exists_native_marked_chamber_angular_comparison_preserves_deep_radius
    (b : MulticurveCutData.Isomorphism D E) (c : Fin (D).components) (W₀ : ClassicalWPSource B)
    (st : WP.Stable ((D).genus c) ((D).boundaryCount c)) :
    NativeOrientedAngularChamberRadiusData Δ F hS hD (z c) (hz c)
      Λ F' hS' hD' (z' (b.vertexEquiv c)) (hz' (b.vertexEquiv c))
      (nativeMarkedBoundaryComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c)
      (nativeMarkedPhysicalComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c) :=
  exists_native_marked_chamber_angular_comparison_of_reference_pants Δ Λ κ hi hs hd hf β
    η ji js jd jf γ b c (W₀.typeData ((D).genus c) ((D).boundaryCount c) st).pants

/-- The original marked angular and cusp correspondence interface. -/
theorem exists_native_marked_chamber_angular_comparison
    (b : MulticurveCutData.Isomorphism D E) (c : Fin (D).components) (W₀ : ClassicalWPSource B)
    (st : WP.Stable ((D).genus c) ((D).boundaryCount c)) :
    NativeOrientedAngularChamberData Δ F hS hD (z c) (hz c)
      Λ F' hS' hD' (z' (b.vertexEquiv c)) (hz' (b.vertexEquiv c))
      (nativeMarkedBoundaryComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c)
      (nativeMarkedPhysicalComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b c) := by
  exact NativeOrientedAngularChamberRadiusData.forgetRadius _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (exists_native_marked_chamber_angular_comparison_preserves_deep_radius Δ Λ κ hi hs hd hf β
      η ji js jd jf γ b c W₀ st)

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
