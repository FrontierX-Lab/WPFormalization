import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutRegularLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalSites

/-! Measurability of the true projected curve map also at critical points. -/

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

open Holonomy.Goldman.Periods

theorem point_measurable (h : CuffSites (hr := hr) F C J α) (i : Idx) :
    Measurable (J.point hr F O i) := by
  let _ : Nonempty (V → X₀) := ⟨fun _ => O.centre 0⟩
  let S := smoothOpen hr i
  let site := fun u : V → X₀ => S ∩ cuffSite (hr := hr) F C J α i u
  have hc : ∀ y ∈ S, ∃ u, site u ∈ 𝓝 y := by
    intro y hy
    obtain ⟨u, _, hu⟩ := h i y hy
    exact ⟨u, inter_mem ((smooth_open hr _).mem_nhds hy) hu⟩
  have hs : MeasurableSet S := (smooth_open hr i).measurableSet
  obtain ⟨u, U, hm, hsub, _, hu⟩ := split_patches site _ hs hc
  let p := J.point hr F O i
  intro A hA
  have hj (j : ℕ) : MeasurableSet (U j ∩ p ⁻¹' A) := by
    let f := coordinates F C (u j) 1
    have hf : ContinuousOn f (U j) := fun x hx =>
      ((hsub j hx).2.2 1).1.continuousAt.continuousWithinAt
    have he (x : V) (hx : x ∈ U j) : p x = quotient F (f x) := by
      obtain ⟨hy, ⟨_, he⟩, _⟩ := hsub j hx
      rw [show p _ = _ from J.point_eq hr F O hy, he]
      unfold f coordinates
      rw [quotient_coords, C.orbit_fibres]
      exact ⟨1, rfl⟩
    have h' := (MeasurableEmbedding.subtype_coe (hm j)).measurableSet_image.mpr
      ((quotient_measurable F).comp (continuousOn_iff_continuous_domRestrict.mp
        hf).measurable hA)
    convert h' using 1
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, by change quotient F (f x) ∈ A; rwa [← he x hx], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by change p y ∈ A; rw [he y y.2]; exact hy⟩
  let q := BorderedWP.forgetMarking P L (O.centre 0)
  have he : p ⁻¹' A = (⋃ j, U j ∩ p ⁻¹' A) ∪ (Sᶜ ∩ (fun _ : V => q) ⁻¹' A) := by
    rw [← iUnion_inter, hu]
    ext y
    by_cases hy : y ∈ S
    · simp [hy]
    have hp : p y = q := J.point_off hr F O hy
    simp [hy, hp]
  exact he.symm ▸ ((MeasurableSet.iUnion hj).union (hs.compl.inter (measurable_const hA)))

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
