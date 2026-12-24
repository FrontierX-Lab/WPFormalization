import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAreaChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPActualFields
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspVolume

/-! Actual mass of the zero-length moduli space, including closed surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Topology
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

theorem zero_chart :
    ChartApproximation h (actualWPStableMeasure g n h 0 (fun _ => le_rfl)) 0 := by
  by_cases hd : 0 < WP.dimension g n
  · let j : Fin (WP.dimension g n) := ⟨0,hd⟩
    obtain ⟨R,hp,hl⟩ := marked_cut (actualWPPants g n h) j (actualWPPeripheral_positive _ _ _)
    obtain ⟨μ,hm⟩ := thick_metric h
    obtain ⟨W,hW⟩ := Forget.Fibre.System.adapted_windows (frames h) h
    let N := markedScalar μ hW (flat_nodes h hm)
    have hn : ∀ i, ∀ x ∈ smoothOpen h i, Semipositive N i x :=
      fun _ _ hx => marked_positive μ hW hx (flat_nodes h hm)
    obtain ⟨σ,hσ,J,_,ha,hr⟩ := uniformized_regular h (Surface.algebraizes h)
      (Surface.Comparison.algebraic_maps h) j R hp hl (N.metrics.curvature 0)
      (marked_read μ hW hm j R hp hl)
      (fun i x hx => Surface.semipositive_liouville h N i hx (hn i x hx))
    let _ := actual_compact h
    obtain ⟨m,⟨A⟩⟩ := (domains h).finite_cover (comparisons h)
    obtain ⟨H,hH⟩ := Boundary.area h A N hn (marked_bounded μ hW hd hm)
    obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n h 0 (fun _ => le_rfl)
    exact J.chart_of_area h (sectionFN (actualWPStableFN g n h 0 (fun _ => le_rfl)) hσ)
      O.retargetSamePhysicalCuffs A N.metrics H hr ha hH
  unfold WP.dimension at hd
  obtain rfl : g = 0 := by omega
  obtain rfl : n = 3 := by omega
  exact trinion_approximation 0 _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
