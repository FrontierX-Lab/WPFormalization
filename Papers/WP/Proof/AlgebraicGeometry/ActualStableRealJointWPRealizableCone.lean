import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizable

/-! The marked Fenchel–Nielsen cone is connected, so the clopen locus suffices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


theorem cone_convex (g n : ℕ) : Convex ℝ (fnPositiveCone g n) := by
  intro x hx y hy a b ha hb he i
  change 0 < a * x.1 i + b * y.1 i
  rcases ha.eq_or_lt with h₁|h₁
  · rw [← h₁,zero_add] at he
    simpa [← h₁,he] using hy i
  exact add_pos_of_pos_of_nonneg (mul_pos h₁ (hx i)) (mul_nonneg hb (hy i).le)

theorem realizable_clopen
    (hu : UniformizesCurves h)
    (hs : ∃ Y : Physical.Object g n, Smooth Y.prestable.projection)
    (ho : IsOpen {r | Realizable h r}) (hc : IsClosed {r | Realizable h r}) :
    AlgebraizesSurfaces h := by
  let U : Set (Class) := BorderedWP.toMarkedClass '' {r | Realizable h r}
  have hp : BorderedWP.toMarkedClass ⁻¹' U = {r | Realizable h r} := by
    ext r
    constructor
    · rintro ⟨s,hs,h₀⟩
      exact Realizable.change h hs (congrArg (forgetMarking (P₀) 0) h₀)
    exact fun hr => ⟨r,hr,rfl⟩
  have hv : IsClopen U := by
    constructor
    · rw [← isOpen_compl_iff]
      change IsOpen (BorderedWP.toMarkedClass ⁻¹' Uᶜ)
      rw [preimage_compl,hp]
      exact hc.isOpen_compl
    change IsOpen (BorderedWP.toMarkedClass ⁻¹' U)
    rwa [hp]
  let F := actualWPStableFN g n h 0 (fun _ => le_rfl)
  have hf := hv.preimage F.chart.symm.continuous
  let _ : PreconnectedSpace (fnPositiveCone g n) :=
    isPreconnected_iff_preconnectedSpace.mp (cone_convex _ _).isPreconnected
  obtain ⟨Y,hY⟩ := hs
  obtain ⟨r,hr⟩ := hu Y
  have hn : (F.chart.symm ⁻¹' U).Nonempty := by
    refine ⟨F.chart (BorderedWP.toMarkedClass r),?_⟩
    rw [mem_preimage,F.chart.symm_apply_apply]
    exact ⟨r,⟨Y,hY,hr⟩,rfl⟩
  intro s
  change s ∈ {r | Realizable h r}
  rw [← hp,mem_preimage]
  have hh : F.chart (BorderedWP.toMarkedClass s) ∈ F.chart.symm ⁻¹' U :=
    (hf.eq_univ hn).symm ▸ mem_univ _
  rwa [mem_preimage,F.chart.symm_apply_apply] at hh


end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
