import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginClippedSpineWalk
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight

/-! Identify the original integer contour height and the actual vertex
address, then read the finite common ancestor from its depth minimum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

private def physicalAddressDepth (v : Option (List Bool)) : ℕ :=
  (v.map (fun p => p.length+1)).getD 0

/-- The original integer depth at an actual vertex of the opposite contour. -/
def finiteOriginIndexedSpineDepth (t : StrictFiniteTree 0) (i : ℕ) : ℕ :=
  physicalAddressDepth (finiteOriginIndexedSpineVertex t i).val

private theorem physical_parent_depth (p : List Bool) : physicalAddressDepth (tagParent p) = p.length := by
  cases p with
  | nil => rfl
  | cons b p => simp [physicalAddressDepth,tagParent,List.length_dropLast]

/-- The same index of the real contour gives exactly the standard
unit-step height after the original reversal of traversal. -/
theorem finiteOriginIndexedSpineDepth_eq_contourHeightAt (t : StrictFiniteTree 0)
    (i : ℕ) (hi : i ≤ (finiteContourOppositeVisits t.val).length) :
    let D := (finiteContourOppositeVisits t.val).length
    (finiteOriginIndexedSpineDepth t i:ℝ) = contourHeightAt (decode t.val.1 t.val.2) ((D:ℝ)-i) := by
  intro D
  let L := (finiteContourEdgeVisits t.val).length
  let T := decode t.val.1 t.val.2
  have hEq : D = L := finiteContourOppositeVisits_length t.val
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t.val
  rcases lt_or_eq_of_le hi with hI | hI
  · let k : Fin D := ⟨i,hI⟩
    let j := (k.cast hEq).rev
    have hJ : j.rev.cast hEq.symm = k := by
      apply Fin.ext
      simp [j,Fin.rev_rev]
    let p := (finiteContourEdgeVisits t.val).get j
    have hGet := finiteContourOppositeVisits_get t.val j
    change (finiteContourOppositeVisits t.val).get (j.rev.cast hEq.symm) = (p.1,!p.2) at hGet
    rw [hJ] at hGet
    have hQ : finiteOppositeVisitAt t.val i = (p.1,!p.2) := by
      simpa only [finiteOppositeVisitAt,List.getElem?_eq_getElem hI,Option.getD_some,List.get_eq_getElem,k] using hGet
    have hJTime : (j.val:ℝ)+1 = (D:ℝ)-i := by
      have hL : i+1 ≤ L := hEq ▸ (Nat.succ_le_of_lt hI)
      change ((L-(i+1):ℕ):ℝ)+1 = _
      rw [Nat.cast_sub hL,Nat.cast_add,Nat.cast_one,←hEq]
      ring
    have hHeight := contourHeightAt_step T j (θ:=1) ⟨zero_le_one,le_rfl⟩
    change contourHeightAt T ((j.val:ℝ)+1) = (p.1.length:ℝ)+if p.2 then 1 else 1-1 at hHeight
    rw [hJTime] at hHeight
    obtain ⟨v,w,hv,hw,_⟩ := finiteOrigin_actual_contour_address_side_pair t (finiteOppositeVisitAt t.val i).1
      (finiteContourOppositeVisits_valid_address t.val _ (finiteOppositeVisitAt_mem hI))
    have hRead := (finiteOriginIndexedSpineVertex_at_visit t hI v w hv hw).1
    rw [hQ] at hRead hv hw
    rw [finiteOriginIndexedSpineDepth,hRead,hHeight]
    cases p.2
    · simp [hv,physical_parent_depth]
    · simp [hw,physicalAddressDepth]
  · have hRoot : (finiteOriginIndexedSpineVertex t D).val = none := by
      simp [finiteOriginIndexedSpineVertex,D,finiteOppositeVisitAt,contourVisitStartTag,
        tagParent,contourCornerTag]
    let j : Fin L := ⟨0,hEq ▸ hD⟩
    have hFirst (V : AngleTree) : (contourEdgeVisits V)[0]? = some ([],true) := by
      cases V <;> simp [contourEdgeVisits]
    have hQ : (finiteContourEdgeVisits t.val).get j = ([],true) := by
      have he : (finiteContourEdgeVisits t.val)[j.val]? = some ([],true) := hFirst T
      rw [List.getElem?_eq_getElem j.isLt] at he
      exact Option.some.inj he
    have hHeight := contourHeightAt_step T j (θ:=0) ⟨le_rfl,zero_le_one⟩
    change contourHeightAt T ((j.val:ℝ)+0) = ((finiteContourEdgeVisits t.val).get j).1.length +
      if ((finiteContourEdgeVisits t.val).get j).2 then 0 else 1-0 at hHeight
    rw [hQ,show j.val = 0 from rfl] at hHeight
    rw [hI,sub_self,finiteOriginIndexedSpineDepth,hRoot]
    simpa [physicalAddressDepth] using hHeight.symm

private theorem physical_parent_child_same_prefix (p : List Bool) (k : ℕ)
    (hk : k+1 ≤ physicalAddressDepth (tagParent p)) :
    (tagParent p).map (List.take k) = (some p).map (List.take k) := by
  cases p with
  | nil => change k+1 ≤ 0 at hk; omega
  | cons b p =>
      change some (((b::p).dropLast).take k) = some ((b::p).take k)
      apply congrArg some
      have h : k ≤ (b::p).length-1 := by rw [physical_parent_depth] at hk; omega
      rw [List.dropLast_eq_take,List.take_take,min_eq_left h]

/-- A minimum-depth interval with both endpoints at that depth has the
identical physical tree vertex at both exact contour occurrences. -/
theorem finiteOriginIndexedSpineVertex_eq_of_depth_minimum
    (t : StrictFiniteTree 0) (a b d : ℕ) (hab : a ≤ b)
    (hB : b ≤ (finiteContourOppositeVisits t.val).length)
    (hA : finiteOriginIndexedSpineDepth t a = d) (hDepthB : finiteOriginIndexedSpineDepth t b = d)
    (hMin : ∀ i, a ≤ i → i ≤ b → d ≤ finiteOriginIndexedSpineDepth t i) :
    finiteOriginIndexedSpineVertex t a = finiteOriginIndexedSpineVertex t b := by
  let V (i : ℕ) := (finiteOriginIndexedSpineVertex t i).val
  apply Subtype.ext
  change V a = V b
  cases d with
  | zero =>
      have hZero (v : Option (List Bool)) (hv : physicalAddressDepth v = 0) : v = none := by
        cases v <;> simp [physicalAddressDepth] at hv ⊢
      exact (hZero (V a) hA).trans (hZero (V b) hDepthB).symm
  | succ k =>
      let S (i : ℕ) := (V i).map (List.take k)
      have hStep (i : ℕ) (hi : a ≤ i) (hj : i < b) : S i = S (i+1) := by
        have hI : i < (finiteContourOppositeVisits t.val).length := hj.trans_le hB
        let p := finiteOppositeVisitAt t.val i
        obtain ⟨v,w,hv,hw,_⟩ := finiteOrigin_actual_contour_address_side_pair t p.1
          (finiteContourOppositeVisits_valid_address t.val p (finiteOppositeVisitAt_mem hI))
        obtain ⟨h₀,h₁⟩ := finiteOriginIndexedSpineVertex_at_visit t hI v w hv hw
        change finiteOriginIndexedSpineVertex t i = (if p.2 then v else w) at h₀
        change finiteOriginIndexedSpineVertex t (i+1) = (if p.2 then w else v) at h₁
        change (finiteOriginIndexedSpineVertex t i).val.map (List.take k) =
          (finiteOriginIndexedSpineVertex t (i+1)).val.map (List.take k)
        rw [h₀,h₁]
        by_cases h : p.2 = true
        · have hLower := hMin i hi hj.le
          change k+1 ≤ physicalAddressDepth (finiteOriginIndexedSpineVertex t i).val at hLower
          simp only [h₀,h,ite_true,hv] at hLower
          simpa only [h,ite_true,hv,hw] using physical_parent_child_same_prefix p.1 k hLower
        · have hLower := hMin (i+1) (hi.trans (Nat.le_succ _)) hj
          change k+1 ≤ physicalAddressDepth (finiteOriginIndexedSpineVertex t (i+1)).val at hLower
          simp only [h₁,h,Bool.false_eq_true,ite_false,hv] at hLower
          simpa only [h,Bool.false_eq_true,ite_false,hv,hw] using (physical_parent_child_same_prefix p.1 k hLower).symm
      have hJoin (i : ℕ) (hi : a ≤ i) : i ≤ b → S a = S i := by
        induction i, hi using Nat.le_induction with
        | base => intro _; rfl
        | succ i hi ih =>
            intro hj
            exact (ih (Nat.le_of_succ_le hj)).trans (hStep i hi hj)
      have hPrefixSame (v : Option (List Bool)) (hv : physicalAddressDepth v = k+1) :
          v.map (List.take k) = v := by
        cases v with
        | none => change 0 = k+1 at hv; omega
        | some p =>
            change p.length+1 = k+1 at hv
            change some (p.take k) = some p
            rw [List.take_of_length_le (show p.length ≤ k by omega)]
      calc
        V a = S a := (hPrefixSame (V a) hA).symm
        _ = S b := hJoin b hab le_rfl
        _ = V b := hPrefixSame (V b) hDepthB

/-- Every actual opposite visit goes through one parent-child edge, so
the integer depth changes by exactly one in the marked direction. -/
theorem finiteOriginIndexedSpineDepth_step (t : StrictFiniteTree 0) (i : ℕ)
    (hi : i < (finiteContourOppositeVisits t.val).length) :
    let p := finiteOppositeVisitAt t.val i
    (finiteOriginIndexedSpineDepth t i = if p.2 then p.1.length else p.1.length+1) ∧
    (finiteOriginIndexedSpineDepth t (i+1) = if p.2 then p.1.length+1 else p.1.length) := by
  intro p
  obtain ⟨v,w,hv,hw,_⟩ := finiteOrigin_actual_contour_address_side_pair t p.1
    (finiteContourOppositeVisits_valid_address t.val p (finiteOppositeVisitAt_mem hi))
  obtain ⟨h₀,h₁⟩ := finiteOriginIndexedSpineVertex_at_visit t hi v w hv hw
  change finiteOriginIndexedSpineVertex t i = (if p.2 then v else w) at h₀
  change finiteOriginIndexedSpineVertex t (i+1) = (if p.2 then w else v) at h₁
  have hV : physicalAddressDepth v.val = p.1.length := by rw [hv,physical_parent_depth]
  have hW : physicalAddressDepth w.val = p.1.length+1 := by rw [hw]; rfl
  simp only [finiteOriginIndexedSpineDepth,h₀,h₁]
  cases p.2 <;> simp [hV,hW]

end WP.V5.Brownian.BC
