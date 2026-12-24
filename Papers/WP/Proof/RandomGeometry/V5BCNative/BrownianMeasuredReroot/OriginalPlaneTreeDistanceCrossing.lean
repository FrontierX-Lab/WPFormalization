import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceArcs

/-! A high interior plateau forces an actual pair of visits of a single
vertex, straddling the plateau. The endpoints may have unequal heights. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "F" => DyckWord.toTree (Subtype.val (Prod.fst q))
local notation "Rank" => Fin (List.length (planeContour (F)))
local notation "opp" => planeContourOppositePerm (F)
local notation "T" => originalPlaneSpatialTree q
local notation "E" => originalPlaneSpatialShapeIndex q
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "H" => planeDyckPrefixHeight (Subtype.val (Prod.fst q))

theorem vertex_return (i : Rank) :
    (L).corner i.val = (L).corner ((opp i).val + 1) := by
  let j := (E).symm (opp i)
  have he : planeSpatialOpposite (T) 0 j = (E).symm i := by
    apply (E).injective
    rw [originalPlaneSpatialShapeIndex_opposite, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply]
    exact planeContourOppositePerm_involutive (F) i
  change (L).corner ((E).symm i).val = (L).corner (j.val + 1)
  rw [(C).contour_corner_fin, ← he]
  exact (originalPlaneLabelledTreePairing hm q).start_at_reverse j

private theorem crossing (i a b j : ℕ) (hia : i ≤ a) (hab : a ≤ b)
    (hbj : b ≤ j) (hj : j ≤ 2 * m)
    (hmid : ∀ k, a ≤ k → k ≤ b → max (H i) (H j) < H k) :
    ∃ r s, i ≤ r ∧ r < a ∧ b < s ∧ s ≤ j ∧ (L).corner r = (L).corner s := by
  let M := max (H i) (H j)
  let S := (Finset.Icc i a).filter (fun k => H k ≤ M)
  have hi : i ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hia⟩, le_max_left _ _⟩
  let r := S.max' ⟨i, hi⟩
  have hr : r ∈ S := S.max'_mem _
  obtain ⟨hr', hrM⟩ := Finset.mem_filter.mp hr
  obtain ⟨hir, hra⟩ := Finset.mem_Icc.mp hr'
  have ha : M < H a := hmid a le_rfl hab
  have ht : r < a := lt_of_le_of_ne hra (fun e => ha.not_ge (e ▸ hrM))
  have hpost (k : ℕ) (hrk : r < k) (hkb : k ≤ b) : M < H k := by
    rcases le_total a k with hak | hka
    · exact hmid k hak hkb
    refine lt_of_not_ge fun h => hrk.not_ge (Finset.le_max' S k ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hir.trans hrk.le, hka⟩, h⟩
  have hs : M < H (r + 1) := hpost _ (Nat.lt_succ_self r) (ht.trans_le hab)
  have hrlen : r < (planeContour (F)).length := by
    rw [planeContour_dyck_duration, q.1.property]
    omega
  let p : Rank := ⟨r, hrlen⟩
  have step := planeContour_prefixHeight_step (F) p
  rw [DyckWord.ofTree_toTree] at step
  have hu : ((planeContour (F)).get p).step = DyckStep.U := by
    by_contra hn
    rw [ite_eq_right hn] at step
    change H (r + 1) + 1 = H r at step
    omega
  rw [ite_eq_left hu] at step
  change H (r + 1) = H r + 1 at step
  have he : H r = M := by omega
  have hd := (planeShape_up_iff q.1 p).mp hu
  have hp := planeContour_opposite_first_height_return (F) p (opp p) hd
    (planeContourOppositePerm_get (F) p)
  rw [DyckWord.ofTree_toTree] at hp
  let s := (opp p).val + 1
  have hrs : r < s := Nat.lt_succ_of_le (Fin.le_def.mp hd.le)
  have hsb : b < s := lt_of_not_ge fun hb' =>
    (hpost s hrs hb').ne' (hp.1.trans he)
  have hsj : s ≤ j := by
    by_contra! hjs
    have h' := hp.2 j (ht.trans_le (hab.trans hbj)) (Nat.le_of_lt_succ hjs)
    exact h'.not_ge ((le_max_right _ _).trans_eq he.symm)
  exact ⟨r, s, hir, ht, hsb, hsj, vertex_return hm q p⟩

theorem slotDistance_crossing (s u v t : I) (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (hmid : ∀ w ∈ Icc u v, max (H (slot m s).val) (H (slot m t).val) < H (slot m w).val) :
    ∃ a ∈ Icc s u, ∃ b ∈ Icc v t, slotDistance hm q a b = 0 := by
  have h (k : ℕ) (ha : (slot m u).val ≤ k) (hb : k ≤ (slot m v).val) :
      max (H (slot m s).val) (H (slot m t).val) < H k := by
    obtain ⟨w, hw, he⟩ := slot_attained hm u v ⟨k, hb.trans_lt (slot m v).isLt⟩ ha hb huv
    have hw' := hmid w hw
    rw [he] at hw'
    exact hw'
  obtain ⟨r, l, hir, hra, hbl, hlj, he⟩ := crossing hm q _ _ _ _
    (slot_mono m hsu) (slot_mono m huv) (slot_mono m hvt)
    (Nat.le_of_lt_succ (slot m t).isLt) h
  obtain ⟨a, ha, har⟩ := slot_attained hm s u ⟨r, hra.trans (slot m u).isLt⟩ hir hra.le hsu
  obtain ⟨b, hb, hbr⟩ := slot_attained hm v t ⟨l, hlj.trans_lt (slot m t).isLt⟩ hbl.le hlj hvt
  refine ⟨a, ha, b, hb, ?_⟩
  unfold slotDistance
  rw [har, hbr]
  simp only [he, SimpleGraph.dist_self, Nat.cast_zero, mul_zero]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
