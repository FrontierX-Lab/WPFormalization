import Papers.WP.Proof.Topology.ActualOppositeSideCircles
import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberAngularComparison
import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualCallerWeakFermi

/-! The angular coordinate used by an individual actual chamber is the
one used by the literal opposite-side regluing of the same original cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge MarkedCut PhysicalCuspLabels
open ConvexDomain FiniteCut.GlobalFactory IntrinsicBoundary WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.FermiCollar

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "v" e:max j:max => (α).symm (sideIndex Δ κ hi hs hd hf β e j)
local notation "z" e:max j:max => GlobalFactory.lift Δ F (v e j)
local notation "C" e:max j:max => pieceDomain Δ F (z e j)
local notation "Γ" e:max j:max => pieceGroup Δ F (z e j)
local notation "K" e:max j:max => ConnectedComponents (boundary (Γ e j) (C e j))
local notation "k" e:max j:max => physicalIndex Δ F (z e j) (lift_mem Δ F _) hf hS hD
  (sideBoundaryIndex Δ κ hi hs hd hf β e j)
local notation "ell" e:max j:max => physicalPeriod Δ F hS hD (z e j) (lift_mem Δ F _) (k e j)

/-- The two actual named sides use exactly the same positive primitive
circumference as their original selected ambient geodesic. -/
theorem marked_side_physical_period (e : Fin r) (j : Fin 2) :
    ell e j = Classes.length Δ (κ e) :=
  congrArg (Classes.length Δ) (sideRawLift_class Δ κ hi hs hd hf β e j)

/-- On the actual quotient of the original chamber, both versions of the
real arclength give the same actual point, with no phase adjustment. -/
theorem marked_side_arclength_eq_native_physicalCircle (e : Fin r) (j : Fin 2) (t : ℝ) :
    sidePoint Δ κ hi hs hd hf β e j (t : AddCircle (Classes.length Δ (κ e))) =
      (physicalCircle Δ F hS hD (z e j) (lift_mem Δ F _) (k e j)
        (t : AddCircle (ell e j))).val.val := by
  apply Subtype.ext
  change (sideCircle Δ κ hi hs hd hf β e j (t : AddCircle (Classes.length Δ (κ e)))).val.val.val = _
  rw [sideCircle_value,physicalCircle_parameter]
  apply congrArg (OrbitSurface.projection (Γ e j))
  change cutLiftAxis Δ (κ e) (sideRawLift Δ κ hi hs hd hf β e j).val.2 t =
    cutLiftAxis Δ (sideRawLift Δ κ hi hs hd hf β e j).val.1.val
      (sideRawLift Δ κ hi hs hd hf β e j).val.2 t
  rw [sideRawLift_class]

/-- The additive circle homeomorphism connecting the two named period
types is the literal same angle used in final original sewing. -/
theorem marked_side_eq_native_physicalCircle (e : Fin r) (j : Fin 2)
    (t : AddCircle (Classes.length Δ (κ e))) :
    sidePoint Δ κ hi hs hd hf β e j t =
      (physicalCircle Δ F hS hD (z e j) (lift_mem Δ F _) (k e j)
        (AddCircle.homeomorphAddCircle (Classes.length Δ (κ e)) (ell e j)
          (Classes.length_pos Δ (κ e)).ne'
          (physicalPeriod_pos Δ F hS hD (z e j) (lift_mem Δ F _) (k e j)).ne' t)).val.val := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  have hR : t * ((Classes.length Δ (κ e))⁻¹ * (ell e j)) = t := by
    rw [marked_side_physical_period Δ κ hi hs hd hf β e j,
      inv_mul_cancel₀ (Classes.length_pos Δ (κ e)).ne',mul_one]
  rw [hR,marked_side_arclength_eq_native_physicalCircle]

/-- The original ordered half-side bit is exactly the side of the
whole actual caller in its original normalized primitive frame. -/
theorem marked_side_actual_frame_sign (e : Fin r) (j : Fin 2)
    (x : ℍ) (hx : x ∈ cutComponent Δ F (z e j)) :
    if finTwoEquiv j then
      (((actualCutLiftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j))⁻¹) • x).re < 0
    else
      0 < (((actualCutLiftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j))⁻¹) • x).re := by
  let a := sideIndex Δ κ hi hs hd hf β e j
  let b := sideBoundaryIndex Δ κ hi hs hd hf β e j
  have hPair : markedSideEquiv Δ κ hi hs hd ⟨v e j,k e j⟩ = (e,j) := by
    rw [← halfSideEquiv_forward Δ κ hi hs hd hf β a b]
    change ((halfSideEquiv Δ κ hi hs hd hf β a)
      ((halfSideEquiv Δ κ hi hs hd hf β a).symm ⟨(e,j),rfl⟩)).val = _
    rw [(halfSideEquiv Δ κ hi hs hd hf β a).apply_symm_apply]
  have hBit := congrArg (fun p : Fin r × Fin 2 => finTwoEquiv p.2) hPair
  change finTwoEquiv (finTwoEquiv.symm
    ((finiteCutSideEmbedding Δ F hS hD (z e j) (lift_mem Δ F _) (k e j)).2)) = finTwoEquiv j at hBit
  rw [finTwoEquiv.apply_symm_apply] at hBit
  change cutLiftSide Δ (z e j) (sideRawLift Δ κ hi hs hd hf β e j).val.1.val
    (sideDeck Δ κ hi hs hd hf β e j) = _ at hBit
  rw [sideRawLift_class] at hBit
  let P := liftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j)
  have hSign := component_oriented_strict Δ F (z e j) (lift_mem Δ F _) (κ e)
    (orderedCutEquiv Δ κ hi e).property (sideDeck Δ κ hi hs hd hf β e j) x hx
  rw [← hBit]
  change (if decide (boundaryAxisAffine P (klein (z e j)) < 0) then (P⁻¹ • x).re < 0
    else 0 < (P⁻¹ • x).re)
  change centerOrientedAffine (boundaryAxisAffine P) (klein (z e j)) (klein x) < 0 at hSign
  by_cases hNeg : boundaryAxisAffine P (klein (z e j)) < 0
  · simp only [hNeg,decide_true,ite_true,centerOrientedAffine] at hSign ⊢
    exact (boundaryAffine_neg_iff P x).mp hSign
  · simp only [hNeg,decide_false,ite_false,centerOrientedAffine,
      ContinuousAffineMap.neg_apply,neg_lt_zero] at hSign ⊢
    exact (boundaryAffine_pos_iff P x).mp hSign

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
