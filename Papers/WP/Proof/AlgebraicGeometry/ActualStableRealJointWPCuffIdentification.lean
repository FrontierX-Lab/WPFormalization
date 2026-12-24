import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanUniformizedPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPClassField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPTrinion

/-! Identify the WP field by actual marked cusp currents for all stable types. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
variable {g n : ℕ} (h : 2 < 2 * g + n)

theorem positive_cuff_class (hd : 0 < WP.dimension g n) :
    CuffClass h ((2 * Real.pi ^ 2) • logarithmic h) := by
  let j : Fin (WP.dimension g n) := ⟨0,hd⟩
  obtain ⟨R,hp,hl⟩ := marked_cut (actualWPPants g n h) j (actualWPPeripheral_positive _ _ _)
  obtain ⟨μ,hm⟩ := thick_metric h
  obtain ⟨W,hW⟩ := Forget.Fibre.System.adapted_windows (frames h) h
  let N := markedScalar μ hW (flat_nodes h hm)
  let α := fun i => extDeriv ((N.metrics.connections.potential 0).form i)
  obtain ⟨σ,hσ,J,hJ⟩ := uniformized_pullback h (Surface.algebraizes h)
    (Surface.Comparison.algebraic_maps h) j R hp hl α (marked_ext_read μ hW hm j R hp hl)
  exact ⟨σ,hσ,J,α,hJ,marked_current μ hW hd hm⟩

theorem actual_cuff_class : HasCuffClass h (cohomologyData g n) := by
  by_cases hd : 0 < WP.dimension g n
  · rw [cohomologyData_stable h]
    exact stableData_cuff_class h (positive_cuff_class h hd)
  unfold WP.dimension at hd
  obtain rfl : g = 0 := by omega
  obtain rfl : n = 3 := by omega
  exact Physical.trinion_wp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
