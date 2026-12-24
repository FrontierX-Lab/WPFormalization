import Papers.WP.Proof.Local.Representation.FrameRooting
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Exact classical obligations for the fixed actual quotient formulas.
No inhabitant is supplied. In particular, these specifications must not be
associated with completed metric/area constructions or with any paper theorem. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory Topology
namespace WP.V5.Local.Representation

/-- Required metric, original-topology and physical-area facts on one actual
quotient. All quantities are already defined formulas, not arbitrary fields. -/
def QuotientGeometrySpecification (Γ : SurfaceGroup) : Prop :=
  (∀ x y, quotientDistance Γ x y = quotientDistance Γ y x) ∧
  (∀ x y z, quotientDistance Γ x z ≤ quotientDistance Γ x y + quotientDistance Γ y z) ∧
  (∀ x y, quotientDistance Γ x y = 0 ↔ x = y) ∧
  (∀ s : Set (OrbitSurface Γ), IsOpen s ↔
    ∀ x ∈ s, ∃ r > 0, ∀ y, quotientDistance Γ x y < r → y ∈ s) ∧
  MeasurableSet (dirichletDomain Γ) ∧
  Set.InjOn (projection Γ) (dirichletDomain Γ) ∧
  projection Γ '' dirichletDomain Γ = Set.univ ∧
  (∀ s : Set ℍ, MeasurableSet s → Set.InjOn (projection Γ) s →
    area Γ (projection Γ '' s) = volume s)

/-- The parameterwise Borel domain graph needed for actual integral kernels. -/
def DirichletFamilyMeasurable : Prop :=
  MeasurableSet {p : SurfaceGroup × ℍ | p.2 ∈ dirichletDomain p.1}

/-- A separate state-space obligation; no Borel surface-group locus is assumed
as a field when defining a law. -/
def SurfaceGroupLocusMeasurable : Prop := MeasurableSet {Γ : SubgroupState | IsSurfaceGroup Γ}

end WP.V5.Local.Representation
