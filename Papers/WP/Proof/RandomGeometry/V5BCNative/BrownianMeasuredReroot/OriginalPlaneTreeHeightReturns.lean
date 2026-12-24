import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeContourDepth
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVisitRank

/-! The original ordered traversal stays inside the child's subtree
between the first and opposite visits of each edge. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

private theorem sibling_length (a : PlaneAddress) : (nextSiblingAddress a).length = a.length := by
  cases a <;> rfl

/-- All ranks after an upward visit and through its reverse depart
from vertices strictly deeper than the initial parent. -/
theorem planeContour_between_opposite_source_depth (f : PlaneForest) (d e : PlaneContourVisit)
    (hd : d ∈ planeContour f) (he : e ∈ planeContour f) (hUp : d.step = U)
    (hAfter : (planeContour f).idxOf d < (planeContour f).idxOf e)
    (hBefore : (planeContour f).idxOf e ≤ (planeContour f).idxOf d.opposite) :
    d.source.length < e.source.length := by
  induction f generalizing d e with
  | nil => simp [planeContour] at hd
  | node a l r ihl ihr =>
    let u : PlaneContourVisit := ⟨[],[0],U⟩
    let v : PlaneContourVisit := ⟨[0],[],D⟩
    let left := PlaneContourVisit.mapAddress (0 :: ·)
    let right := PlaneContourVisit.mapAddress nextSiblingAddress
    let L := (planeContour l).map left
    let R := (planeContour r).map right
    let visits := u :: (L ++ v :: R)
    let rank := fun x => visits.idxOf x
    have hVisits : planeContour (.node a l r) = visits := by
      unfold visits u v L R left right
      rw [planeContour,List.append_assoc,List.append_assoc]
      rfl
    have hN := planeContour_nodup (.node a l r)
    rw [hVisits] at hd he hAfter hBefore hN
    change visits.Nodup at hN
    have hTail := (List.nodup_cons.mp hN).2
    have hDisj := hTail.disjoint
    have hNotU (x : PlaneContourVisit) (hx : x ∈ L ++ v :: R) : u ≠ x := by
      rintro rfl
      exact (List.nodup_cons.mp hN).1 hx
    have hNotV (x : PlaneContourVisit) (hx : x ∈ R) : v ≠ x := by
      rintro rfl
      exact (List.nodup_cons.mp hTail.of_append_right).1 hx
    have rankU : rank u = 0 := List.idxOf_cons_eq _ rfl
    have rankL (x : PlaneContourVisit) (hx : x ∈ L) : rank x = L.idxOf x + 1 := by
      unfold rank visits
      rw [List.idxOf_cons_ne _ (hNotU _ (List.mem_append_left _ hx)),List.idxOf_append_of_mem hx]
    have rankV : rank v = L.length + 1 := by
      have hV : v ∈ v :: R := List.mem_cons_self
      have hNot : v ∉ L := fun h => hDisj h hV
      unfold rank visits
      rw [List.idxOf_cons_ne _ (hNotU _ (List.mem_append_right _ hV)),
        List.idxOf_append_of_notMem hNot,List.idxOf_cons_eq _ rfl]
    have rankR (x : PlaneContourVisit) (hx : x ∈ R) : rank x = L.length + R.idxOf x + 2 := by
      have hV : x ∈ v :: R := List.mem_cons_of_mem _ hx
      have hNot : x ∉ L := fun h => hDisj h hV
      unfold rank visits
      rw [List.idxOf_cons_ne _ (hNotU _ (List.mem_append_right _ hV)),
        List.idxOf_append_of_notMem hNot,List.idxOf_cons_ne _ (hNotV x hx)]
      omega
    have rankLlt (x : PlaneContourVisit) (hx : x ∈ L) : rank x < L.length + 1 := by
      rw [rankL x hx]
      exact Nat.succ_lt_succ (List.idxOf_lt_length_of_mem hx)
    have rankRgt (x : PlaneContourVisit) (hx : x ∈ R) : L.length + 1 < rank x := by
      rw [rankR x hx]
      omega
    have location (x : PlaneContourVisit) (hx : x ∈ visits) : x = u ∨ x ∈ L ∨ x = v ∨ x ∈ R := by
      simpa only [visits,List.mem_cons,List.mem_append] using hx
    change rank d < rank e at hAfter
    change rank e ≤ rank d.opposite at hBefore
    rcases location d hd with rfl | hD | rfl | hD
    · have hOpp : u.opposite = v := rfl
      rw [hOpp,rankV] at hBefore
      rcases location e he with rfl | hE | rfl | hE
      · exact (lt_irrefl _ hAfter).elim
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hE
        change 0 < x.source.length + 1
        omega
      · decide
      · exact (not_lt_of_ge hBefore (rankRgt e hE)).elim
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hD
      have hRev : left x.opposite ∈ L :=
        List.mem_map.mpr ⟨x.opposite,planeContour_opposite_mem l x hx,rfl⟩
      have hOpp : (left x).opposite = left x.opposite := PlaneContourVisit.opposite_mapAddress _ _
      rw [hOpp] at hBefore
      rcases location e he with rfl | hE | rfl | hE
      · rw [rankU] at hAfter
        omega
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hE
        rw [rankL _ hD,rankL _ hE,planeContour_idxOf_mapAddress (fun _ _ h => (List.cons.inj h).2),
          planeContour_idxOf_mapAddress (fun _ _ h => (List.cons.inj h).2)] at hAfter
        rw [rankL _ hE,rankL _ hRev,planeContour_idxOf_mapAddress (fun _ _ h => (List.cons.inj h).2),
          planeContour_idxOf_mapAddress (fun _ _ h => (List.cons.inj h).2)] at hBefore
        have h := ihl x y hx hy hUp (by omega) (by omega)
        change x.source.length + 1 < y.source.length + 1
        omega
      · rw [rankV] at hBefore
        exact (not_lt_of_ge hBefore (rankLlt _ hRev)).elim
      · exact (not_lt_of_ge hBefore ((rankLlt _ hRev).trans (rankRgt _ hE))).elim
    · cases hUp
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hD
      have hRev : right x.opposite ∈ R :=
        List.mem_map.mpr ⟨x.opposite,planeContour_opposite_mem r x hx,rfl⟩
      have hOpp : (right x).opposite = right x.opposite := PlaneContourVisit.opposite_mapAddress _ _
      rw [hOpp] at hBefore
      rcases location e he with rfl | hE | rfl | hE
      · rw [rankU] at hAfter
        omega
      · have hLt := (rankLlt e hE).trans (rankRgt _ hD)
        exact (not_lt_of_ge hLt.le hAfter).elim
      · rw [rankV] at hAfter
        exact (not_lt_of_ge (rankRgt _ hD).le hAfter).elim
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hE
        rw [rankR _ hD,rankR _ hE,planeContour_idxOf_mapAddress nextSiblingAddress_injective,
          planeContour_idxOf_mapAddress nextSiblingAddress_injective] at hAfter
        rw [rankR _ hE,rankR _ hRev,planeContour_idxOf_mapAddress nextSiblingAddress_injective,
          planeContour_idxOf_mapAddress nextSiblingAddress_injective] at hBefore
        have h := ihr x y hx hy hUp (by omega) (by omega)
        change (nextSiblingAddress x.source).length < (nextSiblingAddress y.source).length
        simpa only [sibling_length] using h

/-- The exact opposite of a first visit gives the first return to
the original starting height in the classical ordered plane contour. -/
theorem planeContour_opposite_first_height_return (f : PlaneForest)
    (i j : Fin (planeContour f).length) (hij : i < j)
    (hOpp : (planeContour f).get j = ((planeContour f).get i).opposite) :
    planeDyckPrefixHeight (DyckWord.ofTree f) (j.val+1) =
        planeDyckPrefixHeight (DyckWord.ofTree f) i.val ∧
      ∀ k : ℕ, i.val < k → k ≤ j.val →
        planeDyckPrefixHeight (DyckWord.ofTree f) i.val <
          planeDyckPrefixHeight (DyckWord.ofTree f) k := by
  let l := planeContour f
  let a := l.get i
  let b := l.get j
  have H (k : Fin l.length) : l.idxOf (l.get k) = k.val :=
    (planeContour_nodup f).idxOf_getElem k.val k.isLt
  have ha : a ∈ l := List.get_mem _ _
  have hB : l.idxOf a.opposite = j.val := by rw [←hOpp,H]
  have hUp : a.step = U := (planeContour_step_up_iff_earlier f a ha).mpr (by rw [H,hB]; exact hij)
  refine ⟨?_,?_⟩
  · rw [←planeContour_target_length_eq_next_prefixHeight f j,
      ←planeContour_source_length_eq_prefixHeight f i,hOpp]
    rfl
  · intro k hik hkj
    let d : Fin l.length := ⟨k,hkj.trans_lt j.isLt⟩
    rw [←planeContour_source_length_eq_prefixHeight f i,
      show planeDyckPrefixHeight (DyckWord.ofTree f) k = (l.get d).source.length from
        (planeContour_source_length_eq_prefixHeight f d).symm]
    apply planeContour_between_opposite_source_depth f a (l.get d) ha (List.get_mem _ _) hUp
    · rw [H,H]
      exact hik
    · rw [H,hB]
      exact hkj

private def planeOppositeRank (f : PlaneForest) (i : Fin (planeContour f).length) :
    Fin (planeContour f).length :=
  ⟨(planeContour f).idxOf ((planeContour f).get i).opposite,
    List.idxOf_lt_length_of_mem (planeContour_opposite_mem f _ (List.get_mem _ i))⟩

private theorem planeOppositeRank_get (f : PlaneForest) (i : Fin (planeContour f).length) :
    (planeContour f).get (planeOppositeRank f i) = ((planeContour f).get i).opposite :=
  List.getElem_idxOf (planeOppositeRank f i).isLt

private theorem planeOppositeRank_involutive (f : PlaneForest) : Function.Involutive (planeOppositeRank f) := by
  intro i
  apply (planeContour_nodup f).injective_get
  rw [planeOppositeRank_get,planeOppositeRank_get,PlaneContourVisit.opposite_opposite]

/-- The opposite of each actual ordered forest visit as a permutation
of its genuine finite ranks. -/
def planeContourOppositePerm (f : PlaneForest) : Equiv.Perm (Fin (planeContour f).length) :=
  ⟨planeOppositeRank f,planeOppositeRank f,planeOppositeRank_involutive f,
    planeOppositeRank_involutive f⟩

theorem planeContourOppositePerm_get (f : PlaneForest) (i : Fin (planeContour f).length) :
    (planeContour f).get (planeContourOppositePerm f i) = ((planeContour f).get i).opposite :=
  planeOppositeRank_get f i

theorem planeContourOppositePerm_ne_self (f : PlaneForest) (i : Fin (planeContour f).length) :
    planeContourOppositePerm f i ≠ i := by
  intro h
  have e := planeContourOppositePerm_get f i
  rw [h] at e
  exact (((planeContour f).get i).opposite_ne_self) e.symm

theorem planeContourOppositePerm_involutive (f : PlaneForest) :
    Function.Involutive (planeContourOppositePerm f) := planeOppositeRank_involutive f

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
