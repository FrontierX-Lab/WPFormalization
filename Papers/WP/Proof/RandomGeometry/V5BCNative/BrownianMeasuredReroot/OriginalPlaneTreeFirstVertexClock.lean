import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVisitIndex
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpatialShapeIndex
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReadoutInjective
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVertexAddresses

/-! The Dyck first-visit clock enumerates exactly the vertices of the
original labelled tree. Its address calculation uses the actual visits. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

private theorem up_target_nonempty (f : PlaneForest) (e : PlaneContourVisit)
    (he : e ∈ planeContour f) (hu : e.step = U) : e.target ≠ [] := by
  have h := planeContour_edgeAddress_ne_nil f e he
  rwa [PlaneContourVisit.edgeAddress, hu] at h

private theorem sibling_dropLast (a : PlaneAddress) :
    (nextSiblingAddress a).dropLast = nextSiblingAddress a.dropLast := by
  cases a with
  | nil => rfl
  | cons i l => cases l <;> rfl

private theorem up_parent (f : PlaneForest) (e : PlaneContourVisit)
    (he : e ∈ planeContour f) (hu : e.step = U) : e.target.dropLast = e.source := by
  induction f generalizing e with
  | nil => simp [planeContour] at he
  | node _ s t ihs iht =>
    simp only [planeContour, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at he
    rcases he with ((rfl | ⟨d, hd, rfl⟩) | rfl) | ⟨d, hd, rfl⟩
    · rfl
    · change (0 :: d.target).dropLast = 0 :: d.source
      rw [List.dropLast_cons_of_ne_nil (up_target_nonempty s d hd hu), ihs d hd hu]
    · contradiction
    · change (nextSiblingAddress d.target).dropLast = nextSiblingAddress d.source
      rw [sibling_dropLast, iht d hd hu]

private theorem up_unique (f : PlaneForest) (d e : PlaneContourVisit)
    (hd : d ∈ planeContour f) (he : e ∈ planeContour f)
    (hud : d.step = U) (hue : e.step = U) (ht : d.target = e.target) : d = e := by
  have hs := (up_parent f d hd hud).symm.trans
    ((congrArg List.dropLast ht).trans (up_parent f e he hue))
  cases d
  cases e
  exact PlaneContourVisit.mk.injEq .. |>.mpr ⟨hs, ht, hud.trans hue.symm⟩

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)

local notation "T" => originalPlaneSpatialTree q
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "W" => Subtype.val (Prod.fst q)
local notation "F" => DyckWord.toTree (W)
local notation "L" => originalPlaneSpatialContour (T) 0
local notation "UVisit" => planeSpatialUnlabelledVisit (T) 0
local notation "Rank" => PlaneSpatialRank (T) 0

private def toDyckRank : Fin (m + 1) ≃ Fin ((W).semilength + 1) :=
  finCongr (congrArg Nat.succ q.1.property.symm)

/-- The prefix where a uniformly indexed new vertex is first encountered. -/
def firstVertexClock (k : Fin (m + 1)) : ℕ :=
  planeDyck_firstVisitIndex (W) (toDyckRank q k)

@[simp] theorem firstVertexClock_zero : firstVertexClock q 0 = 0 := by
  unfold firstVertexClock
  rw [show toDyckRank q 0 = 0 from Fin.ext rfl, planeDyck_firstVisitIndex_zero]

theorem firstVertexClock_injective : Function.Injective (firstVertexClock q) :=
  (planeDyck_firstVisitIndex_strictMono (W)).injective.comp (toDyckRank q).injective

private theorem preceding_visit (k : Fin (m + 1)) (hk : 0 < k.val) :
    ∃ i : Rank, i.val + 1 = firstVertexClock q k ∧ (UVisit i).step = U := by
  obtain ⟨j, hj, hu⟩ := planeDyck_firstVisitIndex_preceding_up (W) (toDyckRank q k) hk
  have hl := originalPlaneSpatialContour_shape_readout q
  have hj' : j.val < ((L).map (fun d => d.visit.step)).length := by rw [hl]; exact j.isLt
  have h := List.getElem_of_eq hl hj'
  have hjl := hj'
  rw [List.length_map] at hjl
  refine ⟨⟨j.val, hjl⟩, hj, ?_⟩
  rw [List.getElem_map] at h
  exact h.trans hu

include hm in
theorem firstVertexClock_lt (k : Fin (m + 1)) : firstVertexClock q k < 2 * m := by
  rcases Nat.eq_zero_or_pos k.val with hz | hk
  · rw [show k = 0 from Fin.ext hz, firstVertexClock_zero]
    omega
  obtain ⟨j, hj, hu⟩ := preceding_visit q k hk
  have h := (planeSpatialVisit_up_iff_earlier (T) 0 j).mp hu
  rw [← hj, ← originalPlaneSpatialContour_duration q]
  exact (Nat.succ_le_of_lt h).trans_lt (planeSpatialOpposite (T) 0 j).isLt

/-- The actual labelled vertex at the recorded prefix, including the old root. -/
def firstVertex (k : Fin (m + 1)) : PlaneSpatialVertex (T) 0 :=
  (C).vertex ((C).wrap (firstVertexClock q k))

private theorem firstVertex_address {k : Fin (m + 1)} {i : Rank}
    (hi : i.val + 1 = firstVertexClock q k) :
    (firstVertex hm q k).val.1 = (UVisit i).target := by
  unfold firstVertex
  rw [← hi]
  exact (planeSpatialContour_cyclic_source (T) 0 i).symm

private theorem firstVertex_root : (firstVertex hm q 0).val.1 = [] := by
  unfold firstVertex
  rw [firstVertexClock_zero]
  have hz (t : BinaryTree (Fin 3)) (h : 0 < (originalPlaneSpatialContour t 0).length) :
      (planeSpatialUnlabelledVisit t 0 ⟨0, h⟩).source = [] := by
    cases t with
    | nil => simp [originalPlaneSpatialContour] at h
    | node => rfl
  rw [show (C).wrap 0 = ⟨0, (C).size_pos⟩ from Fin.ext (Nat.zero_mod _)]
  exact hz (T) (C).size_pos

private theorem visit_mem (i : Rank) : UVisit i ∈ planeContour (F) := by
  rw [← originalPlaneSpatialShapeIndex_get]
  exact List.get_mem _ _

private theorem firstVertex_nonroot (k : Fin (m + 1)) (hk : 0 < k.val) :
    firstVertex hm q k ≠ firstVertex hm q 0 := by
  obtain ⟨i, hi, hu⟩ := preceding_visit q k hk
  intro h
  have ha := firstVertex_address hm q hi
  rw [h, firstVertex_root] at ha
  exact up_target_nonempty (F) _ (visit_mem q i) hu ha.symm

theorem firstVertex_injective : Function.Injective (firstVertex hm q) := by
  intro k b h
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · have hk' : k = 0 := Fin.ext hk
    subst k
    by_contra he
    exact firstVertex_nonroot hm q b (Nat.pos_of_ne_zero (fun h => he (Fin.ext h).symm)) h.symm
  rcases Nat.eq_zero_or_pos b.val with hb | hb
  · have hb' : b = 0 := Fin.ext hb
    subst b
    exact (firstVertex_nonroot hm q k hk h).elim
  obtain ⟨i, hi, hui⟩ := preceding_visit q k hk
  obtain ⟨j, hj, huj⟩ := preceding_visit q b hb
  have ha := firstVertex_address hm q hi
  rw [h, firstVertex_address hm q hj] at ha
  have he := up_unique (F) _ _ (visit_mem q j) (visit_mem q i) huj hui ha
  rw [← originalPlaneSpatialShapeIndex_get, ← originalPlaneSpatialShapeIndex_get] at he
  have hj' := (originalPlaneSpatialShapeIndex q).injective ((planeContour_get_injective (F)) he)
  subst j
  exact firstVertexClock_injective q (hi.symm.trans hj)

/-- The order of first upward visits gives the original uniform vertex
indexing, without weighting a vertex by its number of contour occurrences. -/
def firstVertexEquiv : Fin (m + 1) ≃ PlaneSpatialVertex (T) 0 := by
  letI := Finite.of_surjective _ (C).visits
  letI := Fintype.ofFinite (PlaneSpatialVertex (T) 0)
  apply Equiv.ofBijective (firstVertex hm q)
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, originalPlaneLabelledTree_vertex_card hm q]
  exact ⟨firstVertex_injective hm q, rfl⟩

include hm in
/-- The deterministic clock error is bounded by the observed Dyck height. -/
theorem firstVertexClock_error (k : Fin (m + 1)) :
    |(firstVertexClock q k : ℝ) / (2 * m) - (k.val : ℝ) / (m + 1)| ≤
      (planeDyckPrefixHeight (W) (firstVertexClock q k) : ℝ) / (2 * m) + 1 / (m + 1) := by
  have h := planeDyck_firstVisitIndex_timeError (W) (q.1.property.symm ▸ hm) (toDyckRank q k)
  change |(firstVertexClock q k : ℝ) / (2 * (W).semilength) -
    (k.val : ℝ) / ((W).semilength + 1)| ≤
      (planeDyckPrefixHeight (W) (firstVertexClock q k) : ℝ) /
        (2 * (W).semilength) + 1 / ((W).semilength + 1) at h
  rw [q.1.property] at h
  exact h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
