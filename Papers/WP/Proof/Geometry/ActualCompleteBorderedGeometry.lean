import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Geometry.FiniteAreaPrimitiveGeometry
import Papers.WP.Proof.External.ShortSurfaceEulerGeometry

/-! Original complete finite-area B and the same-depth actual core CW consumer. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.External.HyperbolicPacking WP.Topology
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicModel.CompleteFiniteType

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Original whole-domain physical boundary, carried to the original complete orbit surface. -/
def physicalBoundary : Set (OrbitSurface Γ) :=
  ConvexDomain.univIsometryEquiv Γ '' ConvexDomain.boundary Γ univ

omit [IsCancelSMul Γ ℍ] in
theorem physicalBoundary_empty : physicalBoundary Γ = ∅ := by
  simp only [physicalBoundary, ConvexDomain.boundary, ConvexDomain.imageDomain_univ,
    frontier_univ, preimage_empty, image_empty]

def physicalBoundaryNumber : ℕ := Nat.card (ConnectedComponents (physicalBoundary Γ))

omit [IsCancelSMul Γ ℍ] in
theorem physicalBoundaryNumber_zero : physicalBoundaryNumber Γ = 0 := by
  have : IsEmpty (ConnectedComponents (physicalBoundary Γ)) := by
    rw [physicalBoundary_empty]
    exact ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  exact Nat.card_of_isEmpty

variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- Original B on the original complete surface, primitive classes, genuine genus and cusps. -/
def completeBorderedGeometry : BorderedGeometry.{0, 0} where
  surface := ActualSurface.quotientSurface Γ hf
  curves := ActualSurface.primitiveGeometryOfFiniteArea Γ hf
  genus := geometricGenus Γ hf
  cusps := cuspNumber Γ
  boundaries := physicalBoundaryNumber Γ
  euler_negative := by
    rw [physicalBoundaryNumber_zero]
    have h := geometric_stability Γ hf
    omega
  negativeEuler := negativeEuler Γ hf
  euler_eq := by
    rw [physicalBoundaryNumber_zero, Nat.add_zero]
    exact negativeEuler_eq Γ hf
  gauss_bonnet := geometric_gauss_bonnet Γ hf

@[simp] theorem completeBorderedGeometry_surface : (completeBorderedGeometry Γ hf).surface =
    ActualSurface.quotientSurface Γ hf := rfl

@[simp] theorem completeBorderedGeometry_point :
    (completeBorderedGeometry Γ hf).surface.Point = OrbitSurface Γ := rfl

@[simp] theorem completeBorderedGeometry_domain :
    (completeBorderedGeometry Γ hf).surface.domain = univ := rfl

@[simp] theorem completeBorderedGeometry_project :
    (completeBorderedGeometry Γ hf).surface.project = OrbitSurface.projection Γ := rfl

@[simp] theorem completeBorderedGeometry_area :
    (completeBorderedGeometry Γ hf).surface.area = OrbitSurface.area Γ := rfl

@[simp] theorem completeBorderedGeometry_curves : (completeBorderedGeometry Γ hf).curves =
    ActualSurface.primitiveGeometryOfFiniteArea Γ hf := rfl

@[simp] theorem completeBorderedGeometry_primitive :
    (completeBorderedGeometry Γ hf).curves.Primitive = Classes.Primitive Γ := rfl

@[simp] theorem completeBorderedGeometry_representative (c : Classes.Primitive Γ) :
    (completeBorderedGeometry Γ hf).curves.representative c = Classes.representative Γ c := rfl

@[simp] theorem completeBorderedGeometry_classOf (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (completeBorderedGeometry Γ hf).curves.classOf u = Classes.classOf Γ u := rfl

@[simp] theorem completeBorderedGeometry_length (c : Classes.Primitive Γ) :
    (completeBorderedGeometry Γ hf).curves.length c = Classes.length Γ c := rfl

@[simp] theorem completeBorderedGeometry_trace (c : Classes.Primitive Γ) :
    (completeBorderedGeometry Γ hf).curves.trace c = Classes.trace Γ c := rfl

@[simp] theorem completeBorderedGeometry_short (L : ℝ) :
    (completeBorderedGeometry Γ hf).curves.short L =
      ActualSurface.shortClassesOfFiniteArea Γ hf L :=
  rfl

@[simp] theorem completeBorderedGeometry_genus : (completeBorderedGeometry Γ hf).genus =
    geometricGenus Γ hf := rfl

@[simp] theorem completeBorderedGeometry_cusps : (completeBorderedGeometry Γ hf).cusps =
    Nat.card (ParabolicCuspClass Γ) := rfl

@[simp] theorem completeBorderedGeometry_boundary_count :
    (completeBorderedGeometry Γ hf).boundaries =
      Nat.card (ConnectedComponents (physicalBoundary Γ)) := rfl

@[simp] theorem completeBorderedGeometry_boundaries_zero :
    (completeBorderedGeometry Γ hf).boundaries = 0 := physicalBoundaryNumber_zero Γ

/-- The actual whole surface has this genus/cusp standard homeotype, not just an Euler count. -/
def completeBorderedGeometry_finiteTypeHomeomorph :
    (completeBorderedGeometry Γ hf).surface.Point ≃ₜ finiteTypeModel
      (completeBorderedGeometry Γ hf).genus (completeBorderedGeometry Γ hf).cusps :=
  finiteTypeHomeomorph Γ hf

/-- Original integer singular Euler identified by genuine same-core geometry. -/
theorem completeBorderedGeometry_euler : RationalActualCoreEuler.orbitEuler Γ hf =
    (2 : ℤ) - 2 * (completeBorderedGeometry Γ hf).genus -
      (completeBorderedGeometry Γ hf).cusps := geometric_euler Γ hf

theorem completeBorderedGeometry_stability :
    2 < 2 * (completeBorderedGeometry Γ hf).genus + (completeBorderedGeometry Γ hf).cusps :=
  geometric_stability Γ hf

/-- Actual same-depth original core CW, with its genuine inclusion/retraction equivalence. -/
def completeFiniteSurfaceCWModel :
    WP.External.ShortSurfaceEulerGeometry.FiniteSurfaceCWModel (completeBorderedGeometry Γ hf) := by
  let D := corePairData Γ hf
  letI : CWComplex (univ : Set (deepParabolicTruncation Γ D.depth)) := D.cw
  letI : RelCWComplex.Finite (univ : Set (deepParabolicTruncation Γ D.depth)) := D.finiteType
  exact {
    Carrier := deepParabolicTruncation Γ D.depth
    topology := inferInstance
    hausdorff := inferInstance
    cw := D.cw
    finiteType := inferInstance
    dimension_two := D.dimensionTwo
    equivalent := (actualCoreHomotopyEquivAtDepth Γ hf D.depth D.positive
      (D.small.trans (by norm_num))).symm }

@[simp] theorem completeFiniteSurfaceCWModel_carrier :
    (completeFiniteSurfaceCWModel Γ hf).Carrier =
      deepParabolicTruncation Γ (corePairData Γ hf).depth := rfl

/-- This is the original actual core-to-surface equivalence, never a false noncompact identity. -/
theorem completeFiniteSurfaceCWModel_equivalent :
    HEq (completeFiniteSurfaceCWModel Γ hf).equivalent
      (actualCoreHomotopyEquivAtDepth Γ hf (corePairData Γ hf).depth
        (corePairData Γ hf).positive
        ((corePairData Γ hf).small.trans (by norm_num))).symm := HEq.rfl

/-- The actual forward map is precisely the core's subtype inclusion into the same original X. -/
theorem completeFiniteSurfaceCWModel_inclusion (x : (completeFiniteSurfaceCWModel Γ hf).Carrier) :
    (completeFiniteSurfaceCWModel Γ hf).equivalent x = x.val := rfl

end WP.Geometry.HyperbolicModel.CompleteFiniteType
