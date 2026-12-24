import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedSideAngularReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalDescriptorLabels

/-! Convert the angular coordinates of native closed pieces to the
literal opposite-side seaming coordinates of the original cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge MarkedCut PhysicalCuspLabels
open ConvexDomain FiniteCut.GlobalFactory IntrinsicBoundary WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.FermiCollar WP.V5.Local.MarkedReference WP.Topology

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  {n r m l : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (η : Fin l → Classes.Primitive Λ) (ji : Injective η)
  (js : ∀ e, InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ (η e)).axis)
    (Ico 0 (Classes.length Λ (η e))))
  (jd : ∀ i j, i ≠ j → Disjoint (Classes.trace Λ (η i)) (Classes.trace Λ (η j)))
  (jf : OrbitSurface.area Λ univ ≠ ⊤) (γ : Fin m ≃ ParabolicCuspClass Λ)

local notation "F" => orderedCut Δ κ
local notation "F'" => orderedCut Λ η
local notation "a" e:max j:max => sideIndex Δ κ hi hs hd hf β e j
local notation "a'" e:max j:max => sideIndex Λ η ji js jd jf γ e j
local notation "z" e:max j:max => GlobalFactory.lift Δ F ((componentEquiv Δ κ hi hs hd hf β).symm (a e j))
local notation "z'" e:max j:max => GlobalFactory.lift Λ F' ((componentEquiv Λ η ji js jd jf γ).symm (a' e j))
local notation "D" e:max j:max => pieceGroup Δ F (z e j)
local notation "D'" e:max j:max => pieceGroup Λ F' (z' e j)
local notation "C" e:max j:max => pieceDomain Δ F (z e j)
local notation "C'" e:max j:max => pieceDomain Λ F' (z' e j)
local notation "L" e:max => Classes.length Δ (κ e)
local notation "L'" e:max => Classes.length Λ (η e)
local notation "χ" => sidePoint Δ κ hi hs hd hf β
local notation "χ'" => sidePoint Λ η ji js jd jf γ

local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "hS'" => orderedCut_simple Λ η js
local notation "hD'" => orderedCut_disjoint Λ η jd
local notation "k" e:max j:max => physicalIndex Δ F (z e j) (lift_mem Δ F _) hf hS hD
  (sideBoundaryIndex Δ κ hi hs hd hf β e j)
local notation "k'" e:max j:max => physicalIndex Λ F' (z' e j) (lift_mem Λ F' _) jf hS' hD'
  (sideBoundaryIndex Λ η ji js jd jf γ e j)
local notation "ell" e:max j:max => physicalPeriod Δ F hS hD (z e j) (lift_mem Δ F _) (k e j)
local notation "ell'" e:max j:max => physicalPeriod Λ F' hS' hD' (z' e j) (lift_mem Λ F' _) (k' e j)

/-- Reading a signed angular comparison on the named native physical
circle gives the exact same signed rescaling in original sewing. -/
theorem marked_side_angle_from_native (e : Fin r) (j : Fin 2) (e' : Fin l) (j' : Fin 2)
    (f : Space (D e j) (C e j) ≃ₜ Space (D' e' j') (C' e' j')) (s : ℤ)
    (hAngle : ∀ u : AddCircle (ell e j),
      f (physicalCircle Δ F hS hD (z e j) (lift_mem Δ F _) (k e j) u).val.val =
        (physicalCircle Λ F' hS' hD' (z' e' j') (lift_mem Λ F' _) (k' e' j')
          (AddCircle.homeomorphAddCircle (ell e j) (ell' e' j')
            (physicalPeriod_pos Δ F hS hD (z e j) (lift_mem Δ F _) (k e j)).ne'
            (physicalPeriod_pos Λ F' hS' hD' (z' e' j') (lift_mem Λ F' _) (k' e' j')).ne' (s • u))).val.val) :
    ∀ u : AddCircle (L e), f (χ e j u) = χ' e' j'
      (AddCircle.homeomorphAddCircle (L e) (L' e') (Classes.length_pos Δ (κ e)).ne'
        (Classes.length_pos Λ (η e')).ne' (s • u)) := by
  intro u
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [← AddCircle.coe_zsmul,AddCircle.homeomorphAddCircle_apply_mk,
    marked_side_arclength_eq_native_physicalCircle Δ,marked_side_arclength_eq_native_physicalCircle Λ]
  refine (hAngle (u : AddCircle (ell e j))).trans ?_
  rw [← AddCircle.coe_zsmul,AddCircle.homeomorphAddCircle_apply_mk]
  have hR : (s • u) * ((ell e j)⁻¹ * ell' e' j') = (s • u) * ((L e)⁻¹ * L' e') := by
    exact congrArg₂ (fun (p q : ℝ) => (s • u) * (p⁻¹ * q))
      (marked_side_physical_period Δ κ hi hs hd hf β e j)
      (marked_side_physical_period Λ η ji js jd jf γ e' j')
  exact congrArg (fun t : ℝ =>
    (physicalCircle Λ F' hS' hD' (z' e' j') (lift_mem Λ F' _) (k' e' j')
      (t : AddCircle (ell' e' j'))).val.val) hR

/-- The native physical index selected by opposite sewing is exactly its
original descriptor half-side label. -/
theorem marked_side_native_incidence (e : Fin r) (j : Fin 2) :
    nativeMarkedPhysicalHalfSideEquiv Δ κ hi hs hd hf β (a e j) (k e j) = ⟨(e,j),rfl⟩ := by
  change halfSideEquiv Δ κ hi hs hd hf β (a e j)
    ((physicalIndex Δ F (z e j) (lift_mem Δ F _) hf hS hD).symm
      ((physicalIndex Δ F (z e j) (lift_mem Δ F _) hf hS hD)
        (sideBoundaryIndex Δ κ hi hs hd hf β e j))) = _
  rw [Equiv.symm_apply_apply,sideBoundaryIndex,Equiv.apply_symm_apply]

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
