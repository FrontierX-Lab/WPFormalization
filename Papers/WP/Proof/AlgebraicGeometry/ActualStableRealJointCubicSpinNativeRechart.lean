import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeRank

/-! The marked curvature has physical cuff charts for the reflection chosen by the cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

namespace Drop.Genus

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J₀" => SmoothCurves.rotation d₀
variable {i : Index (families h)} {x : RealModel (WP.dimension g n)}

open Surface Forget.Fibre Forget.Fibre.System Relative
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Mₙ" => actualGeometricMarkingGroup (Pₙ)
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0 (Mₙ)
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Filling.Developing.Mirror

theorem native_recharts (hn : 0 < n) (hd : 0 < d₀)
    (J : Identification g (Cₙ)) (hJ : ActualReflection h J)
    (μ : SourceMetric h) {W : NormalWindows (frames h)} (hW : AdaptedWindows W)
    (hm : FlatAtSites h (specialSites h) μ) :
    Recharts (hr := h) (Cₙ) J
      ((markedScalar μ hW (flat_nodes h hm)).metrics.curvature 0) := by
  let _ := actual_marking_countable h
  let j : Fin d₀ := ⟨0,hd⟩
  obtain ⟨R,hp,hl⟩ := marked_cut (Dₙ) j (actualWPPeripheral_positive _ _ _)
  obtain ⟨_,e,_,_,he,κ,hκ,hread⟩ := hJ
  refine all_recharts (Cₙ) (actualWPPeripheral_positive _ _ _) R hp hl J _ ?_
  intro i x hx
  obtain ⟨u,hu,hf,hv⟩ := marked_read μ hW hm j R hp hl i x hx
  let b := κ ∘ u
  have hb (z : V) (a) : (b z).val.hom a = reflectingPSL ((u z).val.hom (e a)) := hκ _ a
  refine ⟨b,mirror_regular (u := u) (u' := b) e hb hu,?_,fun v w => (hv v w).trans ?_⟩
  · filter_upwards [hf] with z hz
    obtain ⟨hs,ho⟩ := hz
    refine ⟨hs,hread _ hs (u z) ?_⟩
    exact Surface.UniformizedBy.unique h _ (u z)
      ((Surface.uniformizes h) ((domains h).curve i (complexify _ z))).choose_spec ho
  exact (pointed_mirror (u' := b) e hb hn he hu R _ v w).symm

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
