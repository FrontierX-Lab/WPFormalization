import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFromNodes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrderedRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMeasuredAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointEnergyRealization

/-! Joint realization from local extension at nodes, ordered cuts and measured periods. -/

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

def NodalComparison : Prop :=
  (∀ g n, ∀ h : WP.Stable g n, Drop.Extension.LocalTest h) ∧
  Leading.OrderedSewing ∧
  ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    ∀ hL : ∀ i, 0 ≤ L i, 0 < WP.dimension g n →
      Physical.Holonomy.Goldman.Periods.MeasuredComparison hs L hL

theorem NodalComparison.common (h : NodalComparison) :
    topologicalPsiTheory.psi = geometricPsi ∧
    ∃ G : WeilPeterssonGeometry.{0,0} topologicalPsiTheory,
      OnJointAtlas G.classes ∧ G.Moduli = actualWPModuli ∧
      (∀ r s L, HEq (G.wpMeasure r s L) (actualWPModuliMeasure r s L)) ∧
      cuspVolume G = measuredCusp ∧
      ∀ (r s : ℕ) (hs : WP.Stable r s),
        (∀ (m : ℕ) (d : Fin s → ℕ), mixedIntegral (G.classes r s) m d = actualMixed hs m d) ∧
        ∀ (L : Fin s → ℝ) (hL : ∀ i, 0 ≤ L i),
          wpVolume G r s L = (actualWPStableMeasure r s hs L hL Set.univ).toReal := by
  have hc : ∀ r s, WP.Stable r s → GermForgetful r s :=
    fun r s hs => Drop.Extension.from_nodes hs (h.1 r s hs)
  have hp := (Physical.Holonomy.Goldman.Periods.positive_measured h.2.2).all
  have hd := h.2.1.sorted hp
  let P := physicalTheory hp hc hd
  have he := WP.PsiTheory.eq_of_unique topologicalPsiTheory P
  refine ⟨(congrArg (fun p : WP.PsiTheory => p.psi) he).trans
    (physical_psi hp hc hd),physicalGeometry hp hc hd topologicalPsiTheory,
    physical_atlas hp,rfl,fun _ _ _ => HEq.rfl,?_,?_⟩
  · funext r s
    rfl
  intro r s hs
  exact ⟨physical_mixed hs hp hc hd _,
    fun L hL => physical_volume_eq hp hc hd _ L hs hL⟩
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
