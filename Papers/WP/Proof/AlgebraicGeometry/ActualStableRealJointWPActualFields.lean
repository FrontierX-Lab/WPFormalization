import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffIdentification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The original cohomology family with its actual marked WP class and fundamental pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External

variable {g n : ℕ} (h : WP.Stable g n)

theorem actual_wolpert :
    HasCuffClass h (cohomologyData g n) ∧
    (cohomologyData g n).wpClass = (2 * Real.pi ^ 2) • (cohomologyData g n).kappa₁ := by
  refine ⟨actual_cuff_class h, ?_⟩
  rw [cohomologyData_stable h]
  change (DirectSum.lof ℝ ℕ (charts h).C.evenClass 1) (cuspClass h (smoothCusp h)) =
    (2 * Real.pi ^ 2) • (DirectSum.lof ℝ ℕ (charts h).C.evenClass 1) (logarithmic h)
  rw [cusp_comparison h _ (smoothCuspLaw h), map_smul]

theorem actual_dm_pairing :
    cohomologyData g n = stableData h ∧
    EvenCohomologyFields.ofDM (cohomologyData g n) = stableAlgebra h ∧
    (stableData h).integral = actualIntegral h ∧
    (stableData h).psi = marked h ∧ (stableData h).kappa₁ = kappa₁ h ∧
    HasCuffClass h (cohomologyData g n) ∧
    (cohomologyData g n).wpClass = (2 * Real.pi ^ 2) • (cohomologyData g n).kappa₁ :=
  ⟨cohomologyData_stable h, (cohomologyData_fields g n).trans (classAlgebra_stable h),
    stableData_integral h, stableData_marked h, stableData_logarithmic h, actual_wolpert h⟩

theorem actual_intersection_classes :
    ∃ D : ∀ g n, DMClasses.{0} g n, D = cohomologyData ∧ OnJointAtlas D ∧
      (∀ g n, ∀ hs : WP.Stable g n, HasCuffClass hs (D g n)) ∧
      (∀ g n, ∀ hs : WP.Stable g n, ∀ d : Fin n → ℕ,
        mixedIntegral (D g n) 0 d =
          actualIntegral hs (@markedProduct n (Carrier hs) (ring hs) (marked hs) d)) ∧
      ∀ g n, ∀ d : Fin n → ℕ, WP.Stable g n → ∑ i, d i ≤ WP.dimension g n →
        mixedIntegral (D g n) (WP.dimension g n - ∑ i, d i) d /
          (WP.dimension g n - ∑ i, d i).factorial = geometricKappaSum g (List.ofFn d) :=
  ⟨cohomologyData, rfl, cohomologyData_atlas, fun _ _ hs => actual_cuff_class hs,
    fun _ _ hs => cohomologyData_pure hs, cohomologyData_transform⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
