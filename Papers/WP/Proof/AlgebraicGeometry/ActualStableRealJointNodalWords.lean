import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNodalExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFlatSites
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMatchedRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWordReadout

/-! Assemble the sparse flat locus, matched cuts and real word coordinates. -/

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

theorem Leading.MatchedSewing.ordered (h : Leading.MatchedSewing) :
    Leading.OrderedSewing := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact ⟨σ,⟨K.ordered⟩⟩

open Physical.Holonomy.Goldman.Periods

theorem NodalComparison.of_words
    (hn : ∀ g n, ∀ h : WP.Stable g n, Drop.Extension.FlatTest h)
    (hs : Leading.MatchedSewing)
    (hw : ∀ (g n : ℕ) (L : Fin n → ℝ) (hr : WP.Stable g n),
      (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → WordComparison hr L) : NodalComparison :=
  ⟨fun g n h => Drop.Extension.local_of_flat h (hn g n h),hs.ordered,
    fun g n L hr hL hd => word_comparison hL (hw g n L hr hL hd)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
