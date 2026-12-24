import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPacket

/-! Refined branch tilings and the unique selected index of each marked curve. -/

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

def cell (b : H) (j : ℕ) : B := ((R.packet j).lift b).cut (R.measurable j)

theorem cell_target (b : H) (j : ℕ) : (R.cell b j).target = R.piece j := by
  apply Branch.cut_target
  rw [(R.packet j).same]
  exact R.inside j

theorem cell_pair (b : H) (j : ℕ) {x : V} (h : x ∈ (R.cell b j).source) :
    Contractions g n (α ((R.cell b j).lift x)) ((R.cell b j).deriv x) ∧
      0 ≤ liouville (α ((R.cell b j).lift x)) :=
  (R.packet j).pairing b x h.1

def tiles {u : V → ℝ} (h : ∀ᵐ y : V, π y ∈ quotient F '' region F O a → u y ≠ 0 → y ∈ K)
    (b : H) : Tiling (region F O a) (quotient F) π u where
  branch := R.cell b
  disjoint := by
    intro i j hij
    rw [R.cell_target,R.cell_target]
    exact R.separate hij
  covers := by simpa only [R.cell_target,R.cover] using h

theorem mem_piece (y : K) : ∃ j, y.val ∈ R.piece j :=
  mem_iUnion.mp (R.cover.symm ▸ y.property)

def index (y : K) : ℕ := (R.mem_piece y).choose

theorem selected (y : K) : y.val ∈ R.piece (R.index y) := (R.mem_piece y).choose_spec

theorem index_eq (y : K) {j : ℕ} (h : y.val ∈ R.piece j) : R.index y = j := by
  by_contra hn
  exact disjoint_left.mp (R.separate hn) (R.selected y) h

def marking (y : K) := (R.packet (R.index y)).mark y.val

theorem marking_mem (y : K) : R.marking y ∈ O.domain a :=
  (R.packet (R.index y)).inside _ (R.inside _ (R.selected y))

theorem cell_identify (b : H) (y : K) (x : V) (j : ℕ) :
    x ∈ (R.cell b j).source ∧ (R.cell b j).lift x = y.val ↔
      R.index y = j ∧ coords F (BorderedWP.move P L C b.val (R.marking y)) = x := by
  constructor
  · rintro ⟨hx,he⟩
    have hy : y.val ∈ R.piece j := by rw [← he]; exact hx.2
    refine ⟨R.index_eq y hy,?_⟩
    rw [marking,R.index_eq y hy,← he]
    exact (R.packet j).label b x hx.1
  · rintro ⟨rfl,rfl⟩
    have ht := R.selected y
    rw [← R.cell_target b] at ht
    obtain ⟨z,hz,h⟩ := ht
    have he : coords F (BorderedWP.move P L C b.val (R.marking y)) = z := by
      rw [marking,← h]
      exact (R.packet _).label b z hz.1
    rw [he]
    exact ⟨hz,h⟩

end Refinement

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
