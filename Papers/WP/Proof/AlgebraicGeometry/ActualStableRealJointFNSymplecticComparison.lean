import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSymplectic

/-! Supply the comparison on each measured slice by contractions and a two-form limit. -/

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

attribute [local instance] measurableAlt borelAlt

theorem of_symplectic (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (h : SymplecticComparison hr L hL) : LocalComparison hr L hL := by
  obtain ⟨O,m,W,π,α,hπ,hc,hα,η,hl,hb⟩ := h
  let F := actualWPStableFN g n hr L hL
  have hR : Registered hr F O W π (derivativeDensity α) := by
    intro a
    obtain ⟨U,hu⟩ := hc a
    exact ⟨U.registration hr W hu⟩
  refine ⟨O,m,W,π,derivativeDensity α,η,hπ,
    fun i => (liouville_continuous (WP.dimension g n)).measurable.comp (hα i),hR,?_,hb⟩
  intro i
  filter_upwards [hl i] with z hz
  intro h'
  simp_rw [fun Ω => chart_density hr W Ω i z h']
  exact ((liouville_continuous _).continuousAt.tendsto).comp (hz h')

end Physical


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
