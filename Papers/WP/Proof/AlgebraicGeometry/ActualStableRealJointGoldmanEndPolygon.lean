import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndPairs
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleChamber

/-! Paired sides complete a prescribed labelled boundary in its actual stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

variable {R : CofiniteSurfaceGroup}
local notation "Word" => Deck R.val

theorem boundary_polygon (K : Subgroup (Deck R.val)) (L : List K) (a : K)
    (hp : Abelianization.of (L.prod * a) = 1) (u v : List Word)
    (he : u ++ v.map Inv.inv = [a.val]) :
    ∃ A : Goldman.Polygon K u v, A.ends = L.map Subtype.val := by
  let W := L ++ [a]
  have hw : Abelianization.of W.prod⁻¹ = 1 := by
    rw [map_inv,show W.prod = L.prod * a by simp [W],hp,inv_one]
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
  have hW : W.map m = L.map m ++ u ++ v.map Inv.inv := by
    rw [List.append_assoc,he]
    simp [W,m]
  rw [hW,List.map_append,hm,List.map_append]
  exact pair_shuffle _ _ _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
