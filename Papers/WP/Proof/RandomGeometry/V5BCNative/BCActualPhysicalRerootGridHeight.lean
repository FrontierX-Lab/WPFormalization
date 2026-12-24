import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourArcCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourCyclicReroot
import Mathlib.Data.Fintype.EquivFin

/-! At every original finite contour corner, the exact angular-tree
height after rerooting is the distance from the new root in the old lifetime. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry

private theorem physicalLeafRerootOldRank_injective (t : FiniteTree) (k : ℕ)
    (r : PhysicalContourRank t) : Function.Injective (physicalLeafRerootOldRank t k r) := by
  intro i j hij
  apply Fin.ext
  have hOrder (i j : PhysicalContourRank (physicalLeafReroot t k))
      (h : physicalLeafRerootOldRank t k r i = physicalLeafRerootOldRank t k r j) :
      i.val ≤ j.val := by
    by_contra! hLt
    have hArc := (physicalLeafReroot_arc t k r i j).mpr hLt
    rw [h] at hArc
    exact (Nat.lt_irrefl _) ((physicalLeafReroot_arc t k r j j).mp hArc)
  exact (hOrder i j hij).antisymm (hOrder j i hij.symm)

private def physicalLeafRerootRankEquiv (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t) :
    PhysicalContourRank (physicalLeafReroot t k) ≃ PhysicalContourRank t :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨physicalLeafRerootOldRank_injective t k r, by
      simp only [PhysicalContourRank,Fintype.card_fin,physicalLeafReroot_duration t k]⟩)

private theorem physicalLeafReroot_separated_edges (t : FiniteTree) (k : ℕ)
    (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    (contourGridOpenEdges (decode (physicalLeafReroot t k).1 (physicalLeafReroot t k).2) i.val).card =
      (contourGridSeparatedEdges (decode t.1 t.2) r.val (physicalLeafRerootOldRank t k r i).val).card := by
  let T := physicalLeafReroot t k
  let R := physicalLeafRerootOldRank t k r
  let e := physicalLeafRerootRankEquiv t k r
  have h (j : PhysicalContourRank T) :
      physicalContourArcOdd T 0 i.val j ↔ physicalContourArcOdd t r.val (R i).val (e j) := by
    change physicalContourArcOdd T 0 i.val j ↔ physicalContourArcOdd t r.val (R i).val (R j)
    unfold physicalContourArcOdd
    have hFlip : physicalContourEdgeFlip t (R j) = R (physicalContourEdgeFlip T j) :=
      physicalLeafReroot_edgeFlip t k r hr j
    have hArc (l : PhysicalContourRank T) :
        contourGridArc r.val (R i).val (R l).val ↔ l.val < i.val :=
      physicalLeafReroot_arc t k r i l
    rw [hFlip,hArc,hArc]
    simp [contourGridArc]
  have hC := Nat.card_congr (e.subtypeEquiv h)
  rw [physicalContourArcOdd_count,physicalContourArcOdd_count] at hC
  have hEmpty : contourGridOpenEdges (decode T.1 T.2) 0 = ∅ := by
    simp [contourGridOpenEdges]
  have hSep : contourGridSeparatedEdges (decode T.1 T.2) 0 i.val =
      contourGridOpenEdges (decode T.1 T.2) i.val := by
    unfold contourGridSeparatedEdges
    rw [hEmpty,Finset.empty_sdiff,Finset.sdiff_empty,Finset.empty_union]
  change 2 * (contourGridSeparatedEdges (decode T.1 T.2) 0 i.val).card =
    2 * (contourGridSeparatedEdges (decode t.1 t.2) r.val (R i).val).card at hC
  rw [hSep] at hC
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hC

private theorem contourGridSeparatedEdges_card (T : AngleTree) (s u : ℕ) :
    ((contourGridSeparatedEdges T s u).card : ℝ) =
      ((contourGridOpenEdges T s).card : ℝ) + ((contourGridOpenEdges T u).card : ℝ) -
        2 * (((contourGridOpenEdges T s) ∩ (contourGridOpenEdges T u)).card : ℝ) := by
  let A := contourGridOpenEdges T s
  let B := contourGridOpenEdges T u
  have hD : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro e he hf
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
  change (((A \ B) ∪ (B \ A)).card : ℝ) = _
  rw [Finset.card_union_of_disjoint hD, Nat.cast_add]
  have hA := congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_sdiff_add_card_inter A B)
  have hB := congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_sdiff_add_card_inter B A)
  push_cast at hA hB
  rw [Finset.inter_comm B A] at hB
  linarith

/-- Exact grid height of the original angular tree at its new physical
root, expressed only in terms of the original contour lifetime. -/
theorem physicalLeafReroot_grid_height (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    let U := physicalLeafReroot t k
    let H := contourHeightAt (decode t.1 t.2)
    let j := physicalLeafRerootOldRank t k r i
    contourHeightAt (decode U.1 U.2) (i.val : ℝ) =
      H (r.val : ℝ) + H (j.val : ℝ) - 2 * sInf (H '' uIcc (r.val : ℝ) (j.val : ℝ)) := by
  intro U H j
  rw [contourHeightAt_grid_eq_openEdges]
  have h := physicalLeafReroot_separated_edges t k r hr i
  change (contourGridOpenEdges (decode U.1 U.2) i.val).card = _ at h
  rw [h,contourGridSeparatedEdges_card]
  change _ = contourHeightAt _ (r.val : ℝ) + contourHeightAt _ (j.val : ℝ) - _
  rw [contourHeightAt_grid_eq_openEdges,contourHeightAt_grid_eq_openEdges]
  suffices hMin : sInf (H '' uIcc (r.val : ℝ) (j.val : ℝ)) =
      (((contourGridOpenEdges (decode t.1 t.2) r.val) ∩
        (contourGridOpenEdges (decode t.1 t.2) j.val)).card : ℝ) by rw [hMin]
  rcases le_total r.val j.val with hR | hJ
  · rw [uIcc_of_le (Nat.cast_le.mpr hR)]
    exact contourHeightAt_infOn_grid _ hR j.isLt.le
  · rw [uIcc_comm,uIcc_of_le (Nat.cast_le.mpr hJ)]
    rw [contourHeightAt_infOn_grid _ hJ r.isLt.le,Finset.inter_comm]

end WP.V5.Brownian.BC
