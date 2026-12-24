import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointIntersections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLowPairing

/-! Normalization on the three-marked rational curve in the simultaneous presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)
local notation "ground" => Spec (CommRingCat.of ℂ)

set_option synthInstance.maxHeartbeats 120000 in
-- The graded ring uses instances on each closed-form quotient.
private theorem unit_component {I A : Type}
    (C : OpenSmoothChartArrows I A (RealModel 0)) :
    DirectSum.component ℝ ℕ C.evenClass 0 (1 : C.evenCohomologyRing) =
      C.quotientWedgeUnit := by
  change DirectSum.component ℝ ℕ C.evenClass 0
    (DirectSum.lof ℝ ℕ C.evenClass 0 C.quotientWedgeUnit) = _
  exact DirectSum.component.lof_self ℝ 0 _

set_option synthInstance.maxHeartbeats 120000 in
-- The graded ring uses instances on each closed-form quotient.
theorem trinion_integrate : integrate r₀ trinion_valuative 1 = 1 := by
  let P := domains r₀
  let R := comparisons r₀
  let _ : CompactSpace P.Orbits := compact r₀ trinion_valuative
  let U := Pieces.compactCover R
  let C := Pieces.realDiagram R
  obtain ⟨i,_,_⟩ := (charts r₀).covers
    (originalRelativeTrinionStableFamily (𝟙 ground))
  change U.pair R (DirectSum.component ℝ ℕ C.evenClass 0 (1 : C.evenCohomologyRing)) = 1
  exact (congrArg (U.pair R) (unit_component C)).trans (U.trinion_one R i)

theorem trinion_vanish : Subsingleton (DegreeTwo r₀) := by
  let e := (charts r₀).C.evenClassCohomologyEquiv 1
  have h := ModuleCat.subsingleton_of_isZero (above_dimension r₀ 2 (by decide))
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

theorem trinion_relation (ω : DegreeTwo r₀) :
    ω = (2 * Real.pi ^ 2) • logarithmic r₀ := trinion_vanish.elim _ _

theorem trinion_mixed (m : ℕ) (d : Fin 3 → ℕ) :
    mixed r₀ trinion_valuative m d = if m + ∑ i, d i = 0 then 1 else 0 := by
  rw [← realized_mixed r₀ trinion_valuative 0 (trinion_relation 0)]
  split
  next h =>
    obtain ⟨rfl, hs⟩ := Nat.add_eq_zero_iff.mp h
    have he (i : Fin 3) : d i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs i (Finset.mem_univ i)
    simp only [WP.External.mixedIntegral, he, pow_zero, Finset.prod_const_one, one_mul]
    exact trinion_integrate
  next h =>
    exact realized_support r₀ trinion_valuative 0 (trinion_relation 0) m d h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
