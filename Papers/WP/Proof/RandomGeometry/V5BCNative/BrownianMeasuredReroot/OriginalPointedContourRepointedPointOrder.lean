import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrderedCycleReturn
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourContractedVertexCycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualCutOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedIndex

/-! The genuine minimum horns have the same cyclic order around the
new point as on the recovered tree boundary. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "R" => c.vertexRotation p
local notation "C" => c.diagonalContractionRotation p r
local notation "Red" => c.repointedContourCycle p r
local notation "Down" => c.repointedDescends r
local notation "AtPoint" => fun d : DD => c.dartVertex (dartFlip (Subtype.val d)) = r

private theorem down_not_at_point (d : DD) : c.dartVertex d.val ≠ r := by
  intro hr
  have hd := d.property
  rw [repointedDescends,hr,SimpleGraph.dist_self] at hd
  omega

private theorem inverseContraction_outside_point (x : D) (hx : c.dartVertex x ≠ r) :
    c.dartVertex ((C).symm x) ≠ r := by
  intro h
  have h' := (c.diagonalContractionRotation_point_iff p r ((C).symm x)).mpr h
  rw [(C).apply_symm_apply] at h'
  exact hx h'

private theorem rootCut_change
    (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r) (d : DD) (hD : c.dartVertex (dartFlip d.val) = r)
    (x : D) (hx : c.dartVertex x ≠ r)
    (h : ¬ (c.splitDualCut p r m hN hV root hRoot d (C x) ↔ c.splitDualCut p r m hN hV root hRoot d x)) :
    x = d.val ∨ x = root.val := by
  classical
  by_contra he
  have he' := not_or.mp he
  exact h (c.splitDualCut_contractedRotation_of_away_from_markers p r m hN hV root hRoot
    d x he'.1 (fun h => hx (h.symm ▸ hD)) he'.2 (fun h => hx (h.symm ▸ hRoot)))

private theorem rootCut_redTransitions
    (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r) (d : DD) (hd : d ≠ root)
    (hD : c.dartVertex (dartFlip d.val) = r) :
    (∀ x : DD, ¬ c.splitDualCut p r m hN hV root hRoot d x.val →
      c.splitDualCut p r m hN hV root hRoot d (Red x).val → Red x = d) ∧
    (∀ x : DD, c.splitDualCut p r m hN hV root hRoot d x.val →
      ¬ c.splitDualCut p r m hN hV root hRoot d (Red x).val → Red x = root) := by
  classical
  let cut : D → Prop := c.splitDualCut p r m hN hV root hRoot d
  change (∀ x : DD, ¬ cut x.val → cut (Red x).val → Red x = d) ∧
    (∀ x : DD, cut x.val → ¬ cut (Red x).val → Red x = root)
  have hRed : firstReturnPerm (C).symm (Down) = Red := by
    rw [firstReturnPerm_symm,c.diagonalContractionRotation_firstReturn p r,Equiv.symm_symm]
  have hAtD := (c.splitDualCut_selected_of_ne_root p r m hN hV root hRoot d hd).1
  have hNotAtRoot := (c.splitDualCut_root_marker p r m hN hV root hRoot d hd hD).1
  let S : D → Prop := fun x => c.dartVertex x ≠ r
  have hStable : ∀ x, S x → S ((C).symm x) := inverseContraction_outside_point c p r
  constructor
  · intro x hx hy
    rw [←hRed] at hy ⊢
    apply firstReturn_transition_target (C).symm (Down) S cut x d
      (down_not_at_point c r x) hStable _ hx hy
    intro a ha ha₀ ha₁
    have hDiff : ¬ (cut (C ((C).symm a)) ↔ cut ((C).symm a)) := by
      rw [(C).apply_symm_apply]
      exact fun he => ha₀ (he.mpr ha₁)
    rcases rootCut_change c p r m hN hV root hRoot d hD _ ha hDiff with he | he
    · exact he
    · exact (hNotAtRoot (he ▸ ha₁)).elim
  · intro x hx hy
    rw [←hRed] at hy ⊢
    apply firstReturn_transition_target (C).symm (Down) S (fun a => ¬ cut a) x root
      (down_not_at_point c r x) hStable _ (by simpa only [not_not] using hx) hy
    intro a ha ha₀ ha₁
    have hDiff : ¬ (cut (C ((C).symm a)) ↔ cut ((C).symm a)) := by
      rw [(C).apply_symm_apply]
      exact fun he => ha₁ (he.mp (of_not_not ha₀))
    rcases rootCut_change c p r m hN hV root hRoot d hD _ ha hDiff with he | he
    · exact (ha₁ (he.symm ▸ hAtD)).elim
    · exact he

/-- Beginning at a genuine minimum horn, the red boundary order on
all minimum horns is exactly the order of their original dual depths. -/
theorem repointedContour_pointIndex_le_iff_depth
    (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r) (d e : DD)
    (hD : c.dartVertex (dartFlip d.val) = r) (hE : c.dartVertex (dartFlip e.val) = r) :
    ((c.repointedContourIndex p r m hN hV root hRoot root).symm d ≤
      (c.repointedContourIndex p r m hN hV root hRoot root).symm e) ↔
    c.splitDualDepth p r m hN hV root hRoot d ≤ c.splitDualDepth p r m hN hV root hRoot e := by
  classical
  by_cases hd : d = root
  · subst d
    change ((c.repointedContourIndex p r m hN hV root hRoot root).symm root).val ≤
      ((c.repointedContourIndex p r m hN hV root hRoot root).symm e).val ↔ _
    rw [c.repointedContourIndex_start,c.splitDualDepth_root]
    simp
  · have hD₀ : c.dualLow r d = 0 := by rw [dualLow,hD,SimpleGraph.dist_self]
    have hE₀ : c.dualLow r e = 0 := by rw [dualLow,hE,SimpleGraph.dist_self]
    have hTransitions := rootCut_redTransitions c p r m hN hV root hRoot d hd hD
    have hCut := singleCycle_cut_suffix (Red)
      (c.repointedContourCycle_orderOf p r m hN hV root hRoot root)
      (c.repointedContourCycle_single_orbit p r m hN hV root hRoot) root d
      (fun a : DD => c.splitDualCut p r m hN hV root hRoot d a.val)
      (c.splitDualCut_root_marker p r m hN hV root hRoot d hd hD).1
      (c.splitDualCut_selected_of_ne_root p r m hN hV root hRoot d hd).1
      hTransitions.1 hTransitions.2 e
    exact hCut.symm.trans (c.splitDualCut_root_index_iff_depth p r m hN hV root hRoot d e hd hD₀ hE₀)

include hN hV in
private theorem pointReturn_of_dual
    (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r) (a b : Subtype (AtPoint)) (hDual : c.dualNext p r b.val = a.val) :
    by classical exact firstReturnPerm (Red) (AtPoint) a = b := by
  classical
  let rank := fun d : DD => ((c.repointedContourIndex p r m hN hV root hRoot root).symm d).val
  let depth : DD → ℕ := c.splitDualDepth p r m hN hV root hRoot
  have hOrder (d e : Subtype (AtPoint)) : rank d.val ≤ rank e.val ↔ depth d.val ≤ depth e.val :=
    c.repointedContour_pointIndex_le_iff_depth p r m hN hV root hRoot _ _ d.property e.property
  have hOrder' (d e : Subtype (AtPoint)) : rank d.val < rank e.val ↔ depth d.val < depth e.val := by
    rw [←not_le,←not_le,hOrder e d]
  apply firstReturn_of_ordered_successor (Red)
    (c.repointedContourCycle_orderOf p r m hN hV root hRoot root)
    (c.repointedContourCycle_single_orbit p r m hN hV root hRoot) (AtPoint) root a b
  change (if rank a.val < rank b.val then
    ∀ x : Subtype (AtPoint), rank a.val < rank x.val → rank b.val ≤ rank x.val
    else ∀ x : Subtype (AtPoint), rank x.val ≤ rank a.val ∧ rank b.val ≤ rank x.val)
  by_cases hB : b.val = root
  · have hRank : rank b.val = 0 := by
      dsimp only [rank]
      rw [hB,c.repointedContourIndex_start]
    rw [ite_eq_right (by omega : ¬ rank a.val < rank b.val)]
    intro x
    refine ⟨(hOrder x a).mpr ?_,by omega⟩
    rw [hB] at hDual
    rw [←hDual]
    exact c.splitDualDepth_point_le_root_next p r m hN hV root hRoot x.val x.property
  · have hStep := c.splitDualDepth_next p r m hN hV root hRoot b.val hB
    rw [hDual] at hStep
    change depth a.val + 1 = depth b.val at hStep
    have hPrev := (hOrder' a b).mpr (by omega)
    rw [ite_eq_left hPrev]
    intro x hX
    have hDp := (hOrder' a x).mp hX
    exact (hOrder b x).mpr (by omega)

include hN hV in
/-- The actual rotation at the newly distinguished vertex sends each
upward incidence to the next minimum horn in the recovered contour. -/
theorem repointedPointRotation_eq_contour_firstReturn
    (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r) (d : Subtype (AtPoint)) :
    (by
      classical
      exact (R) (dartFlip d.val.val) = dartFlip (firstReturnPerm (Red) (AtPoint) d).val.val) := by
  classical
  let x := (R) (dartFlip d.val.val)
  have hx : c.dartVertex x = r :=
    (c.vertexRotation_preserves_vertex p (dartFlip d.val.val)).trans d.property
  have hFlip : dartFlip (dartFlip x) = x := (dartFlip : Equiv.Perm D).left_inv x
  have hAdj := (c.adjacent_iff_exists_dart _ _).mpr ⟨x,rfl,rfl⟩
  have hOne : c.contour.successorGraph.dist (c.dartVertex (dartFlip x)) r = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (hx ▸ hAdj.symm)
  let y : DD := ⟨dartFlip x,by simp only [repointedDescends,hFlip,hx,SimpleGraph.dist_self,hOne,zero_add]⟩
  let e : Subtype (AtPoint) := ⟨y,by change c.dartVertex (dartFlip (dartFlip x)) = r; rw [hFlip,hx]⟩
  have hy : dartFlip e.val.val = x := hFlip
  have hLow : c.dualLow r e.val = 0 := by rw [dualLow,e.property,SimpleGraph.dist_self]
  have h := c.dualNext_low_and_rotation p r e.val
  have hLe : c.dualLow r (c.dualNext p r e.val) ≤ c.dualLow r e.val := h.1
  have hE := h.2 (by omega)
  rw [hy] at hE
  have hDual : c.dualNext p r e.val = d.val := by
    apply Subtype.ext
    apply (dartFlip : Equiv.Perm D).injective
    change _ = dartFlip d.val.val
    rw [hE]
    exact (R).symm_apply_apply _
  rw [c.pointReturn_of_dual p r m hN hV root hRoot d e hDual,hy]

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
