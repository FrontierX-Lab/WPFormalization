import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableLevi
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableNoNodes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanUniformizedPullback

/-! Every stable marked representation is uniformized by a smooth algebraic marked curve. -/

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

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)


open Drop Drop.Extension Drop.Genus Pieces.Moving

theorem algebraizes : AlgebraizesSurfaces h := by
  by_cases hd : d₀ = 0
  · exact algebraizes_zero h hd
  let j : Fin d₀ := ⟨0,Nat.pos_of_ne_zero hd⟩
  obtain ⟨R,hp,hl⟩ := marked_cut (Dₙ) j (actualWPPeripheral_positive _ _ _)
  obtain ⟨μ,hm⟩ := thick_metric h
  obtain ⟨W,hW⟩ := Forget.Fibre.System.adapted_windows (frames h) h
  let N := markedScalar μ hW (flat_nodes h hm)
  apply algebraizes_of_nondegeneration h (no_nodes h) j R hp hl (N.metrics.curvature 0)
    (marked_read μ hW hm j R hp hl)
  exact fun i x hx => semipositive_liouville h N i hx (marked_positive μ hW hx (flat_nodes h hm))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
