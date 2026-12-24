import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPatch

/-! Local physical markings over the smooth locus and their countable disjoint refinement. -/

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

/-- All changes of marking in a single orbifold domain are kept together. -/
structure Packet where
  site : Set V
  mark : V → BorderedWP.MarkedClass P L
  inside : ∀ y ∈ site, mark y ∈ O.domain a
  lift : H → B
  same : ∀ h, (lift h).target = site
  label : ∀ h x, x ∈ (lift h).source →
    coords F (BorderedWP.move P L C h.val (mark ((lift h).lift x))) = x
  pairing : ∀ h x, x ∈ (lift h).source →
    let t := (lift h).lift x
    Contractions g n (α t) ((lift h).deriv x) ∧ 0 ≤ liouville (α t)

def emptyPacket : Packet F O a π α where
  site := ∅
  mark := fun _ => O.centre a
  inside := by simp
  lift := fun _ =>
    { source := ∅, inside := empty_subset _, measurable := MeasurableSet.empty,
      lift := id, deriv := fun _ => 0, smooth := by simp, inj := injOn_id _, projects := by simp }
  same := by simp [Branch.target]
  label := by simp
  pairing := by simp

structure Refinement (K : Set V) where
  packet : ℕ → Packet F O a π α
  piece : ℕ → Set V
  measurable : ∀ j, MeasurableSet (piece j)
  inside : ∀ j, piece j ⊆ (packet j).site
  separate : ∀ {i j}, i ≠ j → Disjoint (piece i) (piece j)
  cover : (⋃ j, piece j) = K

theorem refine_packets {K : Set V} (hK : MeasurableSet K)
    (h : ∀ y ∈ K, ∃ U : Packet F O a π α, U.site ∈ 𝓝 y) :
    Nonempty (Refinement F O a π α K) := by
  let _ : Nonempty (Packet F O a π α) := ⟨emptyPacket F O a π α⟩
  obtain ⟨U,S,m,t,d,c⟩ := split_patches (fun U : Packet F O a π α => U.site) K hK h
  exact ⟨⟨U,S,m,t,d,c⟩⟩

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
