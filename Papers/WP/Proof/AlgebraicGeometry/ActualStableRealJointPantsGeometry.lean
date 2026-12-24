import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDisplayFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPoincareComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDVV
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPositiveGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMeasuredCusp

/-! Connect the actual moving cover, logarithmic bounds and positive-length pants integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory WP.V5.GenuineChildCut



open WP.Analysis.DifferentialPolynomials

def GeometricTests : Prop :=
  (∀ g n, ∀ h : WP.Stable g n, Drop.diskTests h) ∧
  Leading.PositivePants ∧
  ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → Physical.LogComparison hs L

namespace GeometricTests

variable (G : GeometricTests)

include G

theorem columns : PositiveColumns :=
  fun r s h => Drop.columns_of_frames h (Drop.frames_of_disk_tests h (G.1 r s h))

theorem approximation : PhysicalApproximation := (Physical.positive_log G.2.2).all

theorem numerical : topologicalPsiTheory.psi = geometricPsi := by
  let P := physicalTheory G.approximation G.columns.forgetful G.2.1.sorted
  rw [show topologicalPsiTheory = P from WP.PsiTheory.eq_of_unique _ _]
  exact physical_psi G.approximation G.columns.forgetful G.2.1.sorted

def geometry (G : GeometricTests) : WeilPeterssonGeometry.{0,0} topologicalPsiTheory :=
  physicalGeometry G.approximation G.columns.forgetful G.2.1.sorted topologicalPsiTheory

theorem realization :
    OnJointAtlas G.geometry.classes ∧ G.geometry.Moduli = actualWPModuli ∧
    (∀ r s L, HEq (G.geometry.wpMeasure r s L) (actualWPModuliMeasure r s L)) ∧
    ∀ (r s : ℕ) (h : WP.Stable r s),
      (∀ (m : ℕ) (d : Fin s → ℕ), mixedIntegral (G.geometry.classes r s) m d = actualMixed h m d) ∧
      ∀ (L : Fin s → ℝ) (hL : ∀ i, 0 ≤ L i),
        wpVolume G.geometry r s L = (actualWPStableMeasure r s h L hL Set.univ).toReal := by
  refine ⟨physical_atlas G.approximation,rfl,fun _ _ _ => HEq.rfl,?_⟩
  intro r s h
  exact ⟨physical_mixed h G.approximation G.columns.forgetful G.2.1.sorted _,
    fun L hL => physical_volume_eq G.approximation G.columns.forgetful
      G.2.1.sorted _ L h hL⟩

theorem cusp : cuspVolume G.geometry = measuredCusp := by
  funext r s
  rfl

end GeometricTests

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
