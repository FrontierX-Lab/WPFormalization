import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTransport

/-! At each physical point the lift labels are precisely the marked transports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable (a : ℕ) (π : RealModel (WP.dimension g n) → BorderedWP.Moduli P L)
  (α : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)

local notation "H" => BorderedWP.actualStabilizer P L C (O.centre a)
local notation "B" => Branch (region F O a) (quotient F) π

namespace Refinement

variable {F O a π α} {K : Set (RealModel (WP.dimension g n))}
    (R : Refinement F O a π α K)

variable {u : RealModel (WP.dimension g n) → ℝ}
  (hu : ∀ᵐ y : RealModel (WP.dimension g n), π y ∈ quotient F '' region F O a →
    u y ≠ 0 → y ∈ K)
  {x : BorderedWP.MarkedClass P L} (hx : x ∈ O.domain a)

abbrev Labels (x : BorderedWP.MarkedClass P L) := Σ y : K, Transport C (R.marking y) x

def asHit (hx : x ∈ O.domain a) (b : R.Labels x) : Hits (R.tiles hu) (coords F x) :=
  let t : H := ⟨b.2.val,transport_mem F O a hx (R.marking_mem b.1) b.2⟩
  ⟨t, R.index b.1, ((R.cell_identify t b.1 (coords F x) _).mpr
    ⟨rfl,congrArg (coords F) b.2.property⟩).1⟩

theorem asHit_read (b : R.Labels x) :
    read (R.tiles hu) (coords F x) (R.asHit hu hx b) = b.1.val := by
  let t : H := ⟨b.2.val,transport_mem F O a hx (R.marking_mem b.1) b.2⟩
  exact ((R.cell_identify t b.1 (coords F x) _).mpr
    ⟨rfl,congrArg (coords F) b.2.property⟩).2

def hitEquiv (hx : x ∈ O.domain a) : R.Labels x ≃ Hits (R.tiles hu) (coords F x) := by
  refine Equiv.ofBijective (R.asHit hu hx) ⟨?_,?_⟩
  · rintro ⟨y,b⟩ ⟨z,c⟩ h
    have e := congrArg (read (R.tiles hu) (coords F x)) h
    rw [R.asHit_read,R.asHit_read] at e
    obtain rfl : y = z := Subtype.ext e
    have e' : b = c := Subtype.ext (congrArg (fun t => t.1.val) h)
    subst c
    rfl
  rintro ⟨b,j,hj⟩
  have hj' : coords F x ∈ (R.cell b j).source := hj
  let y := (R.cell b j).lift (coords F x)
  have hy : y ∈ K := by
    rw [← R.cover]
    exact mem_iUnion.mpr ⟨j,hj'.2⟩
  let w : K := ⟨y,hy⟩
  have he := (R.cell_identify b w (coords F x) j).mp ⟨hj',rfl⟩
  let c : Transport C (R.marking w) x := ⟨b.val,(coords_measurable F).injective he.2⟩
  refine ⟨⟨w,c⟩,?_⟩
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext he.1))

end Refinement

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
