import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegularPackets

/-! At regular values the retained branches account for every automorphism and every fibre. -/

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

theorem regular_registration (h : J.RegularLoci hr F α) (ha : J.GoodFibres hr F α) :
    Registered hr F O W (fun i => J.regularPoint hr F O α (k i)) (derivativeDensity ξ) := by
  let S (i : Fin m) := (W.piece i).realSupport ∩ regularLocus hr α (k i)
  apply registered_on_fibres hr F O W _ (ξ) S (J.regular_measurable hr F O α W h) _
    (fun _ => inter_subset_left)
  · intro i
    filter_upwards [smooth_full hr (W.piece i)] with y hy hw
    have hs := (W.normalized (comparisons hr) i).supportReal (left_ne_zero_of_mul hw)
    exact ⟨hs,(hy hs).2,right_ne_zero_of_mul hw⟩
  · have hv := ae_all_iff.mpr fun i : Fin m => ha (k i)
    filter_upwards [hv] with z hz
    intro x hx
    obtain ⟨Y,he,hY⟩ := J.classified hr F O W x
    refine ⟨Y,he,?_⟩
    intro i y hy
    rw [hY i y hy]
    constructor
    · rintro ⟨h₀,h₁⟩
      rw [points,J.point_eq hr F O h₀.2] at h₁
      have hh : y ∈ regularLocus hr α (k i) := ⟨h₀.2,hz i x hx y h₀.2 _ h₁⟩
      exact ⟨⟨hy,hh⟩,(J.regularPoint_eq hr F O α hh).trans h₁⟩
    rintro ⟨h₀,h₁⟩
    rw [points,J.point_eq hr F O h₀.2.1]
    exact ⟨⟨hy,h₀.2.1⟩,(J.regularPoint_eq hr F O α h₀.2).symm.trans h₁⟩
  · exact fun a i y hy => J.regular_packets hr F O α W h a i y hy.2
  intro i
  exact (W.piece i).compactReal.measurableSet.inter
    (J.regularLocus_open hr F α h (k i)).measurableSet

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
