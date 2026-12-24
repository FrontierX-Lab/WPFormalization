import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNModerateComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMarkedTests

/-! Conditional joint realization after eliminating frame, height and numerical inputs. -/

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

def EnergyComparison : Prop :=
  (∀ g n, ∀ h : WP.Stable g n, Drop.energyTests h) ∧
  Leading.MarkedDecomposition ∧
  ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → Physical.ModerateComparison hs L

theorem EnergyComparison.common (h : EnergyComparison) :
    topologicalPsiTheory.psi = geometricPsi ∧
    ∃ G : WeilPeterssonGeometry.{0,0} topologicalPsiTheory,
      OnJointAtlas G.classes ∧ G.Moduli = actualWPModuli ∧
      (∀ r s L, HEq (G.wpMeasure r s L) (actualWPModuliMeasure r s L)) ∧
      cuspVolume G = measuredCusp ∧
      ∀ (r s : ℕ) (hs : WP.Stable r s),
        (∀ (m : ℕ) (d : Fin s → ℕ), mixedIntegral (G.classes r s) m d = actualMixed hs m d) ∧
        ∀ (L : Fin s → ℝ) (hL : ∀ i, 0 ≤ L i),
          wpVolume G r s L = (actualWPStableMeasure r s hs L hL Set.univ).toReal := by
  have hc : PositiveColumns := fun r s hs => Drop.energy_columns hs (h.1 r s hs)
  have hp := (Physical.positive_moderate h.2.2).all
  have hd := h.2.1.sorted hp
  let P := physicalTheory hp hc.forgetful hd
  have he := WP.PsiTheory.eq_of_unique topologicalPsiTheory P
  refine ⟨(congrArg (fun p : WP.PsiTheory => p.psi) he).trans
    (physical_psi hp hc.forgetful hd),physicalGeometry hp hc.forgetful hd topologicalPsiTheory,
    physical_atlas hp,rfl,fun _ _ _ => HEq.rfl,?_,?_⟩
  · funext r s
    rfl
  intro r s hs
  exact ⟨physical_mixed hs hp hc.forgetful hd _,
    fun L hL => physical_volume_eq hp hc.forgetful hd _ L hs hL⟩
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
