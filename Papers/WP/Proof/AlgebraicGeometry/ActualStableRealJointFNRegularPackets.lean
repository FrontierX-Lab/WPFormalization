import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNGoods

/-! On the zero-density set use a constant value to retain global measurability. -/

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

variable {m : ℕ} (W : (domains hr).FiniteCover m)
local notation "k" i:max => Cutoff.target (FiniteCover.piece W i)
local notation "ξ" => (fun i : Fin m => α (k i))

open scoped Classical in
def regularPoint (i : Idx) (y : V) : BorderedWP.Moduli P L :=
  if y ∈ regularLocus hr α i then J.point hr F O i y
  else BorderedWP.forgetMarking P L (O.centre 0)

theorem regularPoint_eq {i : Index (families hr)} {y : V} (hy : y ∈ regularLocus hr α i) :
    J.regularPoint hr F O α i y = J.proj ((domains hr).curve i (complexify _ y)) hy.1.2 := by
  rw [regularPoint,ite_eq_left hy,J.point_eq hr F O hy.1]

theorem regular_packets (h : J.RegularLoci hr F α) :
    Uniformizes F O (fun i => J.regularPoint hr F O α (k i)) (ξ)
      (fun i => regularLocus hr α (k i)) := by
  intro a i y hy h'
  apply packet_of_parametrized F O a _ _ _ h'
  obtain ⟨u,hc,hu,hg⟩ := h _ y hy.1 hy.2
  refine ⟨u,hc,?_,hg⟩
  filter_upwards [hu,(regularLocus_open hr F J α h _).eventually_mem hy] with z hz hz'
  rw [J.regularPoint_eq hr F O α hz']
  exact hz.choose_spec

theorem regular_measurable (h : J.RegularLoci hr F α) (i : Fin m) :
    Measurable (J.regularPoint hr F O α (k i)) := by
  apply measurable_of_packets F O _ (ξ) _ (fun i =>
    (J.regularLocus_open hr F α h (k i)).measurableSet) (J.regular_packets hr F O α W h)
    (BorderedWP.forgetMarking P L (O.centre 0)) _ i
  intro j y hy
  exact ite_eq_right hy

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
