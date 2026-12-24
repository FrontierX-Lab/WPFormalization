import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRealRestriction

/-! The full curvature matrix of the Hodge partition connection transforms by
conjugation on every actual chart arrow. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix

namespace Atlas.FramedCover

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

theorem sheet_nonempty : Nonempty (U.Sheets i z) := by
  let _ := U.sheetsFintype i z
  by_contra! h
  have he := (U.partition i z).self_of_nhds
  simp at he

variable (e : Pieces.Arrow (Joint.comparisons st)) {v : Model d} (h : v ∈ e.branch.change.source)

local notation "x" => source e h
local notation "y" => target e h
local notation "g" => Arrow.gauge (change e h)
local notation "D" => fderiv ℂ (e.branch.change : Model d → Model d) v
local notation "R" => restrict D

local notation "S" => realRestrict D

theorem edge_change (a b : U.Sheets e.j y) :
    U.edge e.i x (U.relabel e h a) (U.relabel e h b) =
      (g).forwardReal * (S).mapMatrix (U.edge e.j y a b) * (g).backReal := by
  have hw : U.dw e.i x (U.relabel e h b) =
      (U.dw e.j y b).comp ((D).restrictScalars ℝ) :=
    congrFun (U.dweights_pull e h (fun _ => b)) 0
  rw [edge,edge,hw,U.maurer_change e h,U.maurer_change e h,add_sub_add_left_eq_sub,
    ← sub_mul,← mul_sub,← map_sub,slot_change,realRestrict_slots]

theorem mixed_change :
    U.mixed e.i x =
      (g).forwardReal * (S).mapMatrix (U.mixed e.j y) * (g).backReal := by
  let _ := U.sheetsFintype e.i x
  let _ := U.sheetsFintype e.j y
  obtain ⟨a⟩ := U.sheet_nonempty e.j y
  rw [← U.edge_sum e.i x (U.relabel e h a),← U.edge_sum e.j y a]
  dsimp only
  rw [← (U.relabel e h).sum_comp (U.edge e.i x (U.relabel e h a)),map_sum,
    Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => U.edge_change e h a b

theorem curvature_change :
    U.curvature e.i x =
      (g).forwardReal * (S).mapMatrix (U.curvature e.j y) * (g).backReal := by
  have he : holMap.mapMatrix ((R).mapMatrix (U.holPart e.j y)) =
      (S).mapMatrix ((U.holPart e.j y).map holMap) := by
    ext r s
    exact (realRestrict_hol D (U.holPart e.j y r s)).symm
  rw [curvature,curvature,U.mixed_change e h,U.holPart_change e h,map_add,map_neg,
    mul_add,add_mul,mul_neg,neg_mul]
  congr 1
  change holMap.mapMatrix _ = _
  rw [map_mul,map_mul,he]
  rfl

end Atlas.FramedCover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
