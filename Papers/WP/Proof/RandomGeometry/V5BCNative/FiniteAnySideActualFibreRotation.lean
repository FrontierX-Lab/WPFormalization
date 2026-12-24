import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideActualFibre
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideLeafShape
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideFiniteRootRank

/-! Rotate a genuine chart through the marked patch boundary without changing the original code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteForestCoding RootPrefixGeometry
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

private theorem normalized_support (d : FiniteForestSeed) (z : Triangle) :
    ForestCellSupport (forestVertexGeometryLift (forestVertexGeometry d) z) ↔ ForestCellSupport d := by
  rcases d with ⟨p,⟨x,⟨i,c,point⟩⟩,kids⟩
  rfl

private theorem normalized_rooted_tree (d : FiniteForestSeed) (z : Triangle) (n : ℕ) :
    forestRerootTree (forestVertexGeometryLift (forestVertexGeometry d) z) n =
      forestRerootTree d n := by
  rcases d with ⟨p,⟨x,⟨i,c,point⟩⟩,kids⟩
  rfl

private theorem mkChartPredicate (q : MarkedCode) (b : RootedForestVertexGeometry q.2.2.2.2)
    (hC : ForestCellSupport (forestVertexGeometryLift b.1 q.2.2.2.2))
    (hT : forestRerootTree (forestVertexGeometryLift b.1 q.2.2.2.2) b.2.val = forgetMark q)
    (hM : (finiteMarkedVertex ((cyclicMarkedCode^[b.2.val])
      (fullForestMarkedCode (forestVertexGeometryLift b.1 q.2.2.2.2)))).val =
      (finiteMarkedVertex q).val) : actualForestChartPredicate q b :=
  ⟨hC,hT,hM⟩

set_option maxHeartbeats 680000 in
set_option maxRecDepth 2800 in
-- Rotate the literal seed and then normalize its unused corner and triangle coordinates.
private theorem actualForestChartSuccessor_exists (q : MarkedCode)
    (hN : noRightCubicAngles (forgetMark q)) (a : actualForestChartFibre q) :
    ∃ b : actualForestChartFibre q,
      b.val.1 = successorForestVertexGeometry a.val.1 ∧
      b.val.2.val = nextFiniteLeafRank
        (forestVertexGeometryLift a.val.1 q.2.2.2.2) a.val.2 := by
  let z := q.2.2.2.2
  let f := forestVertexGeometryLift a.val.1 z
  let k := a.val.2
  let s := successorFiniteForest f
  let n := successorPhysicalLeafRank f k
  let t := forestVertexGeometryLift (forestVertexGeometry s) z
  have hj : nextFiniteLeafRank f k < (fullForestTree t).1.numLeaves + 1 := by
    rw [nextFiniteLeafRank_eq]
    exact n.isLt
  let j : Fin ((fullForestTree t).1.numLeaves + 1) := ⟨nextFiniteLeafRank f k,hj⟩
  let b : RootedForestVertexGeometry z := ⟨forestVertexGeometry s,j⟩
  have hFold : forestRerootTree f k.val = forgetMark q := a.property.2.1
  have hp : noRightCubicAngles ⟨f.1.shape,f.2.1.1⟩ :=
    forestPatch_noRight_of_reroot f k.val (hFold.symm ▸ hN)
  have hCells : ForestCellSupport s :=
    (successorFiniteForest_cells_iff f hp).mpr a.property.1
  have hg := successorPhysicalLeafRank_same_root_and_mark f a.property.1.1 hCells.1 k
  have hTree : forestRerootTree s n.val = forgetMark q := hg.1.trans hFold
  have hCell : ForestCellSupport t := (normalized_support s z).mpr hCells
  have hJ : j.val = n.val := nextFiniteLeafRank_eq f k
  have hCurve : forestRerootTree t j.val = forgetMark q :=
    (congrArg (forestRerootTree t) hJ).trans
      ((normalized_rooted_tree s z n.val).trans hTree)
  let Addr (k : ℕ) := (finiteMarkedVertex ((cyclicMarkedCode^[k]) (fullForestMarkedCode t))).val
  have hAddr : Addr j.val = (finiteMarkedVertex q).val :=
    (congrArg Addr hJ).trans
      ((lift_physical_mark_address s z n.val).trans (hg.2.trans a.property.2.2))
  have hData : b.1 = successorForestVertexGeometry a.val.1 :=
    (successorForestVertexGeometry_read f).symm
  have hRank : b.2.val = nextFiniteLeafRank f k := Eq.refl (nextFiniteLeafRank f k)
  exact ⟨⟨b,mkChartPredicate q b hCell hCurve hAddr⟩,hData,hRank⟩

def actualForestChartSuccessor (q : MarkedCode) (hN : noRightCubicAngles (forgetMark q)) :
    actualForestChartFibre q → actualForestChartFibre q :=
  fun a => (actualForestChartSuccessor_exists q hN a).choose

private theorem actualForestChartSuccessor_data (q : MarkedCode)
    (hN : noRightCubicAngles (forgetMark q)) (a : actualForestChartFibre q) :
    (actualForestChartSuccessor q hN a).val.1 = successorForestVertexGeometry a.val.1 ∧
    (actualForestChartSuccessor q hN a).val.2.val = nextFiniteLeafRank
      (forestVertexGeometryLift a.val.1 q.2.2.2.2) a.val.2 :=
  (actualForestChartSuccessor_exists q hN a).choose_spec

set_option maxRecDepth 2800 in
-- Compare the natural ranks before the dependent leaf-index equality.
private theorem rootedForestGeometryRank_injective {z : Triangle} (a b : RootedForestVertexGeometry z)
    (ha : a.1 = b.1)
    (hn : nextFiniteLeafRank (forestVertexGeometryLift a.1 z) a.2 =
      nextFiniteLeafRank (forestVertexGeometryLift b.1 z) b.2) : a = b := by
  obtain ⟨a,k⟩ := a
  obtain ⟨b,l⟩ := b
  change a = b at ha
  subst b
  have hRank : k = l := nextFiniteLeafRank_injective (forestVertexGeometryLift a z) hn
  exact Sigma.ext rfl (heq_of_eq hRank)

theorem actualForestChartSuccessor_injective (q : MarkedCode)
    (hN : noRightCubicAngles (forgetMark q)) :
    Function.Injective (actualForestChartSuccessor q hN) := by
  intro a b h
  let x := actualForestChartSuccessor q hN a
  let y := actualForestChartSuccessor q hN b
  have ha := actualForestChartSuccessor_data q hN a
  have hb := actualForestChartSuccessor_data q hN b
  have hGeom := successorForestVertexGeometry.injective
    (ha.1.symm.trans ((congrArg (fun x : actualForestChartFibre q => x.val.1) h).trans hb.1))
  have hRank := ha.2.symm.trans
    ((congrArg (fun x : actualForestChartFibre q => x.val.2.val) h).trans hb.2)
  exact Subtype.ext (rootedForestGeometryRank_injective a.val b.val hGeom hRank)

theorem actualForestChartSuccessor_degree (q : MarkedCode)
    (hN : noRightCubicAngles (forgetMark q)) (a : actualForestChartFibre q) :
    actualForestChartDegree q (actualForestChartSuccessor q hN a) =
      actualForestChartDegree q a := by
  have hVal := congrArg (fun x : ForestVertexGeometry => x.1.shape.numLeaves + 1)
    (actualForestChartSuccessor_data q hN a).1
  exact hVal.trans (congrArg (fun n => n + 1) (successor_numLeaves a.val.1.1.shape))

private def forestSlotRankNat (d : FiniteForestSeed) (n : ℕ)
    (h : n < (fullForestTree d).1.numLeaves + 1) : ℕ :=
  (leafOrder d.1.shape (forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d ⟨n,h⟩))).val

private theorem forestSlotRankNat_congr {d e : FiniteForestSeed} {m n : ℕ}
    (hd : d = e) (hn : m = n)
    (hm : m < (fullForestTree d).1.numLeaves + 1)
    (h : n < (fullForestTree e).1.numLeaves + 1) :
    forestSlotRankNat d m hm = forestSlotRankNat e n h := by
  subst e n
  rfl

private theorem forestSlotRankNat_reset (d : FiniteForestSeed) (z : Triangle) (n : ℕ)
    (hd : n < (fullForestTree d).1.numLeaves + 1)
    (hr : n < (fullForestTree (forestVertexGeometryLift (forestVertexGeometry d) z)).1.numLeaves + 1) :
    forestSlotRankNat (forestVertexGeometryLift (forestVertexGeometry d) z) n hr =
      forestSlotRankNat d n hd := by
  unfold forestSlotRankNat
  rw [forestPhysicalLeafSlot_from_shape,forestPhysicalLeafSlot_from_shape,
    forestPhysicalLeafSlot_shape_only,forestPhysicalLeafSlot_shape_only]
  rcases d with ⟨p,⟨x,⟨i,c,point⟩⟩,kids⟩
  rfl

set_option maxHeartbeats 980000 in
set_option maxRecDepth 2800 in
-- The selected leaf and reoriented patch carry dependent indices.
theorem actualForestChartSuccessor_slot (q : MarkedCode)
    (hN : noRightCubicAngles (forgetMark q)) (a : actualForestChartFibre q) :
    actualForestChartSlotRank q (actualForestChartSuccessor q hN a) =
      if actualForestChartSlotRank q a = 0 then actualForestChartDegree q a - 1
      else actualForestChartSlotRank q a - 1 := by
  let z := q.2.2.2.2
  let d := forestVertexGeometryLift a.val.1 z
  let k := a.val.2
  let b := (actualForestChartSuccessor q hN a).val
  let s := d.1.shape
  let j := forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k)
  let ds := successorFiniteForest d
  let ks := successorPhysicalLeafRank d k
  let t := forestVertexGeometryLift b.1 z
  let t' := forestVertexGeometryLift (forestVertexGeometry ds) z
  have hr := actualForestChartSuccessor_data q hN a
  have hp : b.1 = forestVertexGeometry ds := hr.1.trans (successorForestVertexGeometry_read d)
  have ht : t = t' := congrArg (fun x => forestVertexGeometryLift x z) hp
  have hk : b.2.val = ks.val := hr.2.trans (nextFiniteLeafRank_eq d k)
  have hBound : ks.val < (fullForestTree t').1.numLeaves + 1 := ks.isLt
  have hGeom : forestSlotRankNat t b.2.val b.2.isLt = forestSlotRankNat ds ks.val ks.isLt :=
    (forestSlotRankNat_congr ht hk b.2.isLt hBound).trans (forestSlotRankNat_reset ds z _ _ _)
  let w := forestPhysicalLeafSlot ds (forestPhysicalLeafAtRank ds ks)
  have hLeft : actualForestChartSlotRank q (actualForestChartSuccessor q hN a) =
      (leafOrder (successorShape s) w).val := hGeom
  have hw : w = successorLeafEquiv s j := forestPhysicalLeafRank_slot_successor d k
  have hNext : (leafOrder (successorShape s) w).val =
      if (leafOrder s j).val = 0 then s.numLeaves + 1 - 1 else (leafOrder s j).val - 1 := by
    rw [hw,successorLeafOrdered_rank]
    cases j with
    | inl u =>
      cases u
      rw [inverseRotate_incoming,leafOrder_incoming,ite_eq_left rfl]
      rfl
    | inr i =>
      rw [inverseRotate_nonroot,leafOrder_nonroot_val]
      have hNe : 1 + (leafNodeOrder s i).val ≠ 0 := by omega
      rw [ite_eq_right hNe]
      change (leafNodeOrder s i).val = 1 + (leafNodeOrder s i).val - 1
      omega
  exact hLeft.trans hNext

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
