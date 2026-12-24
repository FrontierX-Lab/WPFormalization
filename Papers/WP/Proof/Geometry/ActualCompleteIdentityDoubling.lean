import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry
import Papers.WP.Proof.Geometry.ActualPacking

/-! Identity complete model for the actual empty-physical-boundary finite-area B. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

namespace WP.Geometry.HyperbolicModel.CompleteFiniteType

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The original interface permits this SAME complete model in the empty-boundary case. -/
def identityDoubling : DoublingClassics (completeBorderedGeometry Γ hf) where
  complete := ActualSurface.quotientSurface Γ hf
  curves := ActualSurface.primitiveGeometryOfFiniteArea Γ hf
  packing := ActualSurface.packingClassicsOfFiniteArea Γ hf
  includePoint := id
  point_injective := Function.injective_id
  local_isometry := by
    intro p
    exact ⟨1, zero_lt_one, fun _ _ _ _ => rfl⟩
  includePrimitive := id
  primitive_injective := Function.injective_id
  length_preserved := fun _ => rfl
  trace_preserved := by
    intro c
    exact (Set.image_id _).symm
  area_double := by
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The branch is certified by the actual original whole-domain boundary being empty. -/
theorem identityDoubling_empty_boundary :
    physicalBoundary Γ = ∅ ∧ (completeBorderedGeometry Γ hf).boundaries = 0 :=
  ⟨physicalBoundary_empty Γ, completeBorderedGeometry_boundaries_zero Γ hf⟩

@[simp] theorem identityDoubling_complete : (identityDoubling Γ hf).complete =
    ActualSurface.quotientSurface Γ hf := rfl

@[simp] theorem identityDoubling_same_surface : (identityDoubling Γ hf).complete =
    (completeBorderedGeometry Γ hf).surface := rfl

@[simp] theorem identityDoubling_curves : (identityDoubling Γ hf).curves =
    ActualSurface.primitiveGeometryOfFiniteArea Γ hf := rfl

@[simp] theorem identityDoubling_packing : (identityDoubling Γ hf).packing =
    ActualSurface.packingClassicsOfFiniteArea Γ hf := rfl

@[simp] theorem identityDoubling_includePoint :
    (identityDoubling Γ hf).includePoint = (id : OrbitSurface Γ → OrbitSurface Γ) := rfl

@[simp] theorem identityDoubling_includePrimitive : (identityDoubling Γ hf).includePrimitive =
    (id : Classes.Primitive Γ → Classes.Primitive Γ) := rfl

@[simp] theorem identityDoubling_length (c : Classes.Primitive Γ) :
    (identityDoubling Γ hf).curves.length ((identityDoubling Γ hf).includePrimitive c) =
      Classes.length Γ c := rfl

@[simp] theorem identityDoubling_trace (c : Classes.Primitive Γ) :
    (identityDoubling Γ hf).curves.trace ((identityDoubling Γ hf).includePrimitive c) =
      Classes.trace Γ c := rfl

@[simp] theorem identityDoubling_area : (identityDoubling Γ hf).complete.area =
    OrbitSurface.area Γ := rfl

end WP.Geometry.HyperbolicModel.CompleteFiniteType
