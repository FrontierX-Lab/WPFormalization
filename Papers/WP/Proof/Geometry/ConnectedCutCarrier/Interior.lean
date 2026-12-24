import Papers.WP.Proof.Geometry.ConnectedCutCarrier.SourceSides

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCut
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

/-- Only the CONSTRUCTED Type0 interior is unwrapped; no arbitrary
high-universe carrier is shrunk. -/
def upliftInteriorHomeomorph (A : BorderedGeometry.{0, 0}) :
    intrinsicInterior (WP.V5.Stage1.IntrinsicULift.liftBordered.{u, v} A) ≃ₜ
      intrinsicInterior A where
  toFun p := ⟨p.val.down, (WP.V5.Stage1.IntrinsicULift.mem_liftInterior A p.val.down).mp p.property⟩
  invFun p := ⟨ULift.up p.val, (WP.V5.Stage1.IntrinsicULift.mem_liftInterior A p.val).mpr p.property⟩
  left_inv p := Subtype.ext (ULift.up_down p.val)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := ((Homeomorph.ulift : ULift.{u} A.surface.Point ≃ₜ A.surface.Point).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((Homeomorph.ulift : ULift.{u} A.surface.Point ≃ₜ A.surface.Point).symm.continuous.comp
    continuous_subtype_val).subtype_mk _

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Γ F)
  (hf : OrbitSurface.area Γ univ ≠ ⊤)
  (hs : ∀ c ∈ F, Set.InjOn
    (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))

local notation "M" => FiniteCut.pieceGroup Γ F z
local notation "C" => FiniteCut.pieceDomain Γ F z
local notation "B" => FiniteCut.OriginalBD.borderedGeometry Γ F z hz hf hs hd

include hz hf hs hd

/-- The actual interior of the original completed cut quotient is the
actual open chamber in its SAME subgroup cover. -/
def slInteriorToOrbit : intrinsicInterior B ≃ₜ FiniteCut.componentOrbitImage Γ F z where
  toFun p := ⟨p.val.val,
    (FiniteCut.IntrinsicBoundary.mem_intrinsicInterior Γ F z hz hf hs hd p.val).mp p.property⟩
  invFun q := by
    have hqC : q.val ∈ imageDomain M C := by
      obtain ⟨x, hx, he⟩ := q.property
      exact ⟨x, subset_closure hx, he⟩
    let p : (B).surface.Point := ⟨q.val, hqC⟩
    exact ⟨p, (FiniteCut.IntrinsicBoundary.mem_intrinsicInterior Γ F z hz hf hs hd p).mpr q.property⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv p := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

def slPieceInteriorHomeomorph :
    intrinsicInterior B ≃ₜ FiniteCut.ambientComponentImage Γ F z :=
  (slInteriorToOrbit Γ F z hz hf hs hd).trans (FiniteCut.componentOrbitHomeomorph Γ F z)

theorem slPieceInteriorHomeomorph_point (p : intrinsicInterior B) :
    (slPieceInteriorHomeomorph Γ F z hz hf hs hd p).val =
      FiniteCut.closedPieceAmbientMap Γ F z p.val := rfl

end WP.V5.Stage1.ConnectedCut
