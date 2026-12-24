import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLeafGap
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIndexedCubicTurns

/-! The actual nearest marked leaf on the opposite clock is within the
precise leaf-free step bound from the same original finite tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC
open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WP.V5.Brownian

private theorem actualOppositeContourLeafTimes_of_flag (t : StrictFiniteTree 0)
    (j : Fin (finiteContourOppositeVisits t.val).length)
    (h : contourVisitHitsLeaf (decode t.val.1 t.val.2) ((finiteContourOppositeVisits t.val).get j) = true) :
    ∃ q : Fin (t.val.1.numLeaves+1),
      (actualOppositeContourLeafTimes t.val.1.numLeaves t q:ℝ) =
        ((j.val:ℝ)+1) / (finiteContourOppositeVisits t.val).length := by
  let T := decode t.val.1 t.val.2
  let p := ((finiteContourOppositeVisits t.val).get j).1
  have hV : ValidAddress (.inl t.val) p :=
    finiteContourOppositeVisits_valid_address t.val _ (List.getElem_mem j.isLt)
  let v := addressVertex (.inl t.val) p hV
  have hTree : treeAfter T p = some .nil := by
    unfold contourVisitHitsLeaf at h
    change (match treeAfter T p with
      | some .nil => ((finiteContourOppositeVisits t.val).get j).2
      | _ => false) = true at h
    cases hT : treeAfter T p with
    | none => simp [hT] at h
    | some U => cases U <;> simp_all
  have hTrue : ((finiteContourOppositeVisits t.val).get j).2 = true := by
    unfold contourVisitHitsLeaf at h
    change (match treeAfter T p with
      | some .nil => ((finiteContourOppositeVisits t.val).get j).2
      | _ => false) = true at h
    simpa only [hTree] using h
  have hv : IsLeaf (.inl t.val) v := by
    unfold IsLeaf
    rw [finiteOrigin_vertexAngles_of_owned_address t v p rfl,hTree]
    rfl
  obtain ⟨q,hq⟩ := finitePhysicalLeafAddressAt_surj t v hv
  obtain ⟨i,hi,hTime⟩ := actualOppositeContourLeafTimes_at_entry_end t.val.1.numLeaves t q p hq
  have he : (finiteContourOppositeVisits t.val).get j = (p,true) := Prod.ext rfl hTrue
  have hIJ : i.val = j.val :=
    (finiteContourOppositeVisits_nodup t.val).eq_of_getElem_eq i.isLt j.isLt (hi.trans he.symm)
  exact ⟨q,hIJ ▸ hTime⟩

private theorem nearestLeafTime_has_no_strictly_between {n : ℕ} (time : Fin (n+1) → I) (s : I)
    (q : Fin (n+1)) :
    (time q:ℝ) ∉ Ioo (min (s:ℝ) (nearestLeafTime time s:ℝ))
      (max (s:ℝ) (nearestLeafTime time s:ℝ)) := by
  intro h
  let u := nearestLeafTime time s
  have hMin := nearestLeafIndex_min time s q
  change |(s:ℝ)-(u:ℝ)| ≤ |(s:ℝ)-(time q:ℝ)| at hMin
  change min (s:ℝ) (u:ℝ) < time q ∧ (time q:ℝ) < max (s:ℝ) (u:ℝ) at h
  by_cases he : (s:ℝ) ≤ (u:ℝ)
  · rw [min_eq_left he,max_eq_right he] at h
    rw [abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonpos (sub_nonpos.mpr h.1.le)] at hMin
    linarith only [hMin,h.2]
  · have he' : (u:ℝ) ≤ (s:ℝ) := le_of_not_ge he
    rw [min_eq_right he',max_eq_left he'] at h
    rw [abs_of_nonneg (sub_nonneg.mpr he'),abs_of_nonneg (sub_nonneg.mpr h.2.le)] at hMin
    linarith only [hMin,h.1]

/-- In the same actual opposite contour, any point and its selected
nearest original marked leaf are separated by at most twice the
longest one-sided branch plus four step units. -/
theorem actualOppositeContour_nearestLeaf_step_bound (t : StrictFiniteTree 0) (s : I) :
    let times := actualOppositeContourLeafTimes t.val.1.numLeaves t
    let D := ((finiteContourOppositeVisits t.val).length:ℝ)
    D*|(s:ℝ)-(nearestLeafTime times s:ℝ)| ≤
      2*(maxExtremeBranchLength (decode t.val.1 t.val.2):ℝ)+4 := by
  intro times D
  let u := nearestLeafTime times s
  let L := finiteContourOppositeVisits t.val
  let T := decode t.val.1 t.val.2
  let z₀ := min (s:ℝ) (u:ℝ)
  let z₁ := max (s:ℝ) (u:ℝ)
  let a := ⌈D*z₀⌉₊
  let b := ⌊D*z₁⌋₊
  let W := (L.drop a).take (b-a-1)
  have hD : 0 < D := Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  have h₀ : 0 ≤ z₀ := le_min s.2.1 u.2.1
  have h₁ : 0 ≤ z₁ := s.2.1.trans (le_max_left _ _)
  have h₁' : z₁ ≤ 1 := max_le s.2.2 u.2.2
  have hb : b ≤ L.length := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (mul_nonneg hD.le h₁)).trans <| by
      change D*z₁ ≤ D
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁' hD.le
  have hWlen : W.length = b-a-1 := by
    simp only [W,List.length_take,List.length_drop]
    exact min_eq_left (by omega)
  have hW : W <:+: contourOppositeVisits T :=
    (List.take_prefix _ (L.drop a)).isInfix.trans (List.drop_suffix _ L).isInfix
  have hFree (q : List Bool × Bool) (hq : q ∈ W) : contourVisitHitsLeaf T q = false := by
    by_contra hNo
    have hYes : contourVisitHitsLeaf T q = true := Bool.eq_true_of_ne_false hNo
    obtain ⟨j,hj,hRead⟩ := List.mem_iff_getElem.mp hq
    have hLim : a+j+1 < b := by rw [hWlen] at hj; omega
    let idx : Fin L.length := ⟨a+j,by omega⟩
    have hQ : L.get idx = q := by
      simpa only [W,List.getElem_take,List.getElem_drop,List.get_eq_getElem,idx] using hRead
    have hFlag : contourVisitHitsLeaf T (L.get idx) = true := by rw [hQ]; exact hYes
    obtain ⟨k,hTime⟩ := actualOppositeContourLeafTimes_of_flag t idx hFlag
    obtain ⟨hLeft,hRight⟩ : z₀ < (times k:ℝ) ∧ (times k:ℝ) < z₁ := by
      change (times k:ℝ) = ((idx.val:ℝ)+1)/D at hTime
      rw [hTime,lt_div_iff₀ hD,div_lt_iff₀ hD]
      have hCeil : D*z₀ ≤ (a:ℝ) := Nat.le_ceil _
      have hFloor : (b:ℝ) ≤ D*z₁ := Nat.floor_le (mul_nonneg hD.le h₁)
      have hMid : (a:ℝ) ≤ idx.val := Nat.cast_le.mpr (Nat.le_add_right a j)
      have hUp : (idx.val:ℝ)+1 < b := by exact_mod_cast hLim
      constructor <;> linarith only [hCeil,hFloor,hMid,hUp]
    exact nearestLeafTime_has_no_strictly_between times s k ⟨hLeft,hRight⟩
  have hLen := contourOppositeVisits_leaf_free_gap_le T W hW hFree
  rw [hWlen] at hLen
  have hLenR : ((b-a-1:ℕ):ℝ) ≤ 2*(maxExtremeBranchLength T:ℝ)+1 := by
    exact_mod_cast hLen
  have ha : (a:ℝ) < D*z₀+1 := Nat.ceil_lt_add_one (mul_nonneg hD.le h₀)
  have hb' : D*z₁ < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hSub : (b:ℝ)-(a:ℝ) ≤ ((b-a-1:ℕ):ℝ)+1 := by
    by_cases h : a+1 ≤ b
    · rw [Nat.cast_sub (show 1 ≤ b-a by omega),Nat.cast_sub (show a ≤ b by omega),Nat.cast_one]
      ring_nf; rfl
    · have ht : (b:ℝ) ≤ a := Nat.cast_le.mpr (by omega)
      linarith only [ht,Nat.cast_nonneg (α:=ℝ) (b-a-1)]
  have hDiff : z₁-z₀ = |(s:ℝ)-(u:ℝ)| := by
    by_cases he : (s:ℝ) ≤ (u:ℝ)
    · rw [show z₁ = (u:ℝ) from max_eq_right he,show z₀ = (s:ℝ) from min_eq_left he,
        abs_of_nonpos (sub_nonpos.mpr he)]
      ring
    · have he' := le_of_not_ge he
      rw [show z₁ = (s:ℝ) from max_eq_left he',show z₀ = (u:ℝ) from min_eq_right he',
        abs_of_nonneg (sub_nonneg.mpr he')]
  rw [←hDiff,mul_sub]
  linarith only [hLenR,ha,hb',hSub]

end WP.V5.Brownian.BC
