import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegularFibres

/-! The regular set is open. Almost all targets have every marked preimage in this set. -/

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


open Pieces

namespace Identification

variable (J : Identification g C)
  (α : Index (families hr) → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
local notation "Idx" => Index (families hr)
local notation "X₀" => BorderedWP.MarkedClass P L

def GoodFibres : Prop :=
  ∀ i, ∀ᵐ z : V, ∀ x : X₀, coords F x = z → ∀ y ∈ smoothOpen hr i,
    ∀ h, J.proj ((domains hr).curve i (complexify _ y)) h = BorderedWP.forgetMarking P L x →
      liouville (α i y) ≠ 0

def RegularLoci : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, liouville (α i y) ≠ 0 →
    ∃ u : V → X₀, ContinuousAt u y ∧
      (∀ᶠ z in 𝓝 y, ∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
        BorderedWP.forgetMarking P L (u z)) ∧
      ∀ b : WPSource.MappingClass P M, ∀ᶠ z in 𝓝 y,
        RegularAt g n (coordinates F C u b) (α i z) z

def regularLocus (i : Idx) : Set V := {y | y ∈ smoothOpen hr i ∧ liouville (α i y) ≠ 0}

theorem regularLocus_open (h : J.RegularLoci hr F α) (i : Idx) :
    IsOpen (regularLocus hr α i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy,hn⟩
  obtain ⟨u,_,_,hu⟩ := h i y hy hn
  filter_upwards [(smooth_open hr i).eventually_mem hy,hu 1] with z hz hz'
  obtain ⟨_,_,hc,hp⟩ := hz'
  exact ⟨hz,right_ne_zero_of_mul ((signed_jacobian hc hp).trans_ne one_ne_zero)⟩

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
