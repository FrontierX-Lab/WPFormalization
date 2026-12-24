import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPantsPeripheral

/-! Form the polygon of an ordered chamber with any number of returning edges. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise
namespace Shore



variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "Word" => Deck R.val

theorem ordered_polygon (K : Subgroup (Deck R.val)) (L A : List K)
    (hp : Abelianization.of (L ++ A).prod = 1) (u v : List Word)
    (he : (A.map Subtype.val).Perm (u ++ v.map Inv.inv)) :
    ∃ B : Goldman.Polygon K u v, B.ends = L.map Subtype.val := by
  let W := L ++ A
  have hw : Abelianization.of W.prod⁻¹ = 1 := by rw [map_inv,hp,inv_one]
  obtain ⟨s,t,hs,ht⟩ := commutator_sides hw
  let m := K.subtype
  have hv : (W ++ s).prod = 1 := by rw [List.prod_append,hs,mul_inv_cancel]
  refine ⟨⟨L.map m,(W ++ s).map m,t.map m,?_,?_,?_⟩, rfl⟩
  · rw [List.prod_hom,hv,map_one]
  · intro b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact y.property
  rw [List.map_append]
  refine ((ht.map m).append_left _).trans ?_
  have hm : (t.map Inv.inv).map m = (t.map m).map Inv.inv := by
    simp only [List.map_map,Function.comp_def,map_inv]
  have hW : (W.map m).Perm (L.map m ++ u ++ v.map Inv.inv) := by
    rw [List.append_assoc,show W = L ++ A from rfl,List.map_append]
    exact he.append_left _
  refine (hW.append_right _).trans ?_
  rw [List.map_append,hm,List.map_append]
  exact pair_shuffle _ _ _ _

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
