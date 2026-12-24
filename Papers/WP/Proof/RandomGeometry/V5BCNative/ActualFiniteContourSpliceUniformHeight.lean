import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteContourSpliceClocks
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitEndpoints

/-! A physical contour splice controls the full unscaled height path at
matched unit-interval times. The bound depends only on the removed visits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry

private theorem physicalContourClock_has_step (D : ℕ) (hD : 0 < D) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) D) :
    ∃ (i : Fin D) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ x = i.val + r := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · let n := Nat.floor x
    have hn : (n : ℝ) ≤ x := Nat.floor_le hx.1
    have hi : n < D := Nat.cast_lt.mp (hn.trans_lt h)
    have he : x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨⟨n,hi⟩,x-n,⟨sub_nonneg.mpr hn,by linarith⟩,by simp⟩
  · let i : Fin D := ⟨D-1,by omega⟩
    refine ⟨i,1,⟨zero_le_one,le_rfl⟩,?_⟩
    rw [h,show (i.val : ℝ) = (D : ℝ) - 1 by simp [i,Nat.cast_sub (by omega : 1 ≤ D)]]
    ring

private theorem contourHeightAt_equal_visit {T V : AngleTree}
    (i : Fin (contourEdgeVisits T).length) (j : Fin (contourEdgeVisits V).length)
    (h : (contourEdgeVisits T).get i = (contourEdgeVisits V).get j)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    contourHeightAt T (i.val + r) = contourHeightAt V (j.val + r) := by
  rw [contourHeightAt_step T i hr,contourHeightAt_step V j hr,h]

set_option maxHeartbeats 1700000 in
-- Use the actual original visit clocks on both sides of a deleted block.
/-- Replacing the entire inserted DFS block by its attaching visits
changes the full height path, at the same normalized times, by at most
four plus the number of removed directed visits. -/
theorem original_contour_splice_uniform_height_bound (T V : AngleTree)
    (p : List Bool) (before block after : List (List Bool × Bool))
    (hFull : contourEdgeVisits T = before ++ block ++ after)
    (hShort : contourEdgeVisits V = before ++ [(p, true), (p, false)] ++ after)
    (hHead : block.head? = some (p, true)) (hLen : 2 ≤ block.length) (s : I) :
    |contourHeightAt T ((contourEdgeVisits T).length * (s : ℝ)) -
      contourHeightAt V ((contourEdgeVisits V).length * (s : ℝ))| ≤
        ((block.length - 2 : ℕ) : ℝ) + 4 := by
  let A := (contourEdgeVisits T).length
  let B := (contourEdgeVisits V).length
  let m := block.length - 2
  have hA : A = before.length + block.length + after.length := by
    change (contourEdgeVisits T).length = _
    rw [hFull,List.length_append,List.length_append]
  have hB : B = before.length + 2 + after.length := by
    change (contourEdgeVisits V).length = _
    rw [hShort,List.length_append,List.length_append]
    rfl
  have hAB : A = B + m := by omega
  let x := (A : ℝ) * (s : ℝ)
  let y := (B : ℝ) * (s : ℝ)
  have hx : x ∈ Icc (0 : ℝ) A := ⟨mul_nonneg (Nat.cast_nonneg _) s.property.1,by
    simpa only [x,mul_one] using mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg A)⟩
  have hy : y ∈ Icc (0 : ℝ) B := ⟨mul_nonneg (Nat.cast_nonneg _) s.property.1,by
    simpa only [y,mul_one] using mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg B)⟩
  have hxy : x - y = (m : ℝ) * (s : ℝ) := by
    dsimp only [x,y]
    rw [hAB,Nat.cast_add]
    ring
  have hs₀ : 0 ≤ (m : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg _) s.property.1
  have hs₁ : (m : ℝ) * (s : ℝ) ≤ m := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg m)
  have hStepT (j : Fin A) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      (j.val : ℝ) + r ∈ Icc (0 : ℝ) A := by
    have hj : (j.val : ℝ) + 1 ≤ A := by exact_mod_cast j.isLt
    exact ⟨by linarith [hr.1,Nat.cast_nonneg (α := ℝ) j.val],by linarith [hr.2]⟩
  have hStepV (i : Fin B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      (i.val : ℝ) + r ∈ Icc (0 : ℝ) B := by
    have hi : (i.val : ℝ) + 1 ≤ B := by exact_mod_cast i.isLt
    exact ⟨by linarith [hr.1,Nat.cast_nonneg (α := ℝ) i.val],by linarith [hr.2]⟩
  have hLT := lipschitzOnWith_iff_dist_le_mul.mp (contourHeightAt_lipschitzOnWith T)
  have hLV := lipschitzOnWith_iff_dist_le_mul.mp (contourHeightAt_lipschitzOnWith V)
  have hLipT (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) A) (hb : b ∈ Icc (0 : ℝ) A) :
      |contourHeightAt T a - contourHeightAt T b| ≤ |a-b| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hLT a ha b hb
  have hLipV (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) B) (hb : b ∈ Icc (0 : ℝ) B) :
      |contourHeightAt V a - contourHeightAt V b| ≤ |a-b| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hLV a ha b hb
  obtain ⟨i,r,hr,he⟩ := physicalContourClock_has_step B (by omega) hy
  have hMatched (j : Fin A) (hVisit : (contourEdgeVisits T).get j = (contourEdgeVisits V).get i)
      (hShift : 0 ≤ (j.val : ℝ) - i.val ∧ (j.val : ℝ) - i.val ≤ m) :
      |contourHeightAt T x - contourHeightAt V y| ≤ (m : ℝ) + 4 := by
    have hEq := contourHeightAt_equal_visit j i hVisit hr
    rw [he,←hEq]
    refine (hLipT x (j.val + r) hx (hStepT j hr)).trans ?_
    apply abs_le.mpr
    exact ⟨by linarith [hxy,he,hShift.2],by linarith [hxy,he,hShift.1]⟩
  change |contourHeightAt T x - contourHeightAt V y| ≤ (m : ℝ) + 4
  by_cases hBefore : i.val < before.length
  · let j : Fin A := ⟨i.val,by omega⟩
    have hV : (contourEdgeVisits V)[i.val]? = before[i.val]? := by
      have hi : i.val < (before ++ [(p, true), (p, false)]).length := by
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      rw [hShort,List.getElem?_append_left hi,List.getElem?_append_left hBefore]
    have hT : (contourEdgeVisits T)[j.val]? = before[i.val]? := by
      have hj : j.val < (before ++ block).length := by
        simp only [j,List.length_append]
        omega
      rw [hFull,List.getElem?_append_left hj,List.getElem?_append_left hBefore]
    have helem := hT.trans hV.symm
    rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem i.isLt] at helem
    exact hMatched j (Option.some.inj helem) (by simp [j])
  by_cases hAfter : before.length + 2 ≤ i.val
  · let j : Fin A := ⟨i.val + m,by omega⟩
    have hV : (contourEdgeVisits V)[i.val]? = after[i.val - (before.length + 2)]? := by
      rw [hShort,List.getElem?_append_right (by simpa using hAfter)]
      simp
    have hT : (contourEdgeVisits T)[j.val]? = after[i.val - (before.length + 2)]? := by
      rw [hFull,List.getElem?_append_right (by simp [j]; omega)]
      have hIndex : j.val - (before ++ block).length = i.val - (before.length + 2) := by
        simp only [j,List.length_append]
        omega
      rw [hIndex]
    have helem := hT.trans hV.symm
    rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem i.isLt] at helem
    refine hMatched j (Option.some.inj helem) ?_
    simp only [j,Nat.cast_add,add_sub_cancel_left]
    simp
  · let j : Fin A := ⟨before.length,by omega⟩
    let k : Fin B := ⟨before.length,by omega⟩
    have hT : (contourEdgeVisits T)[j.val]? = some (p, true) := by
      rw [hFull,List.getElem?_append_left (by simp [j]; omega),
        List.getElem?_append_right le_rfl,Nat.sub_self,←List.head?_eq_getElem?,hHead]
    have hV : (contourEdgeVisits V)[k.val]? = some (p, true) := by
      rw [hShort,List.getElem?_append_left (by simp [k]),
        List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    have helem := hT.trans hV.symm
    rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem k.isLt] at helem
    have hZero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have hh := contourHeightAt_equal_visit j k (Option.some.inj helem) hZero
    simp only [j,k,add_zero] at hh
    have hAJ : (before.length : ℝ) ∈ Icc (0 : ℝ) A := by
      simpa only [j,add_zero] using hStepT j hZero
    have hBK : (before.length : ℝ) ∈ Icc (0 : ℝ) B := by
      simpa only [k,add_zero] using hStepV k hZero
    have hiLo : (before.length : ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt hBefore
    have hiHi : (i.val : ℝ) + 1 ≤ before.length + 2 := by
      exact_mod_cast lt_of_not_ge hAfter
    have hyLo : (before.length : ℝ) ≤ y := by linarith [hr.1]
    have hyHi : y ≤ (before.length : ℝ) + 2 := by linarith [hr.2]
    have hxLo : (before.length : ℝ) ≤ x := by linarith
    have hxHi : x ≤ (before.length : ℝ) + m + 2 := by linarith
    have hTL := (hLipT x before.length hx hAJ).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hxLo)]; linarith : |x - before.length| ≤ (m : ℝ)+2)
    have hVL := (hLipV before.length y hBK hy).trans
      (by rw [abs_of_nonpos (sub_nonpos.mpr hyLo)]; linarith : |(before.length : ℝ) - y| ≤ 2)
    calc
      _ = |(contourHeightAt T x - contourHeightAt T before.length) +
         (contourHeightAt V before.length - contourHeightAt V y)| := by rw [hh]; congr 1; ring
      _ ≤ |contourHeightAt T x - contourHeightAt T before.length| +
         |contourHeightAt V before.length - contourHeightAt V y| := abs_add_le ..
      _ ≤ (m : ℝ) + 4 := by linarith

private theorem contourHeightAt_origin (T : AngleTree) : contourHeightAt T 0 = 0 := by
  have hLen : 0 < (contourEdgeVisits T).length := by cases T <;> simp [contourEdgeVisits]
  let i : Fin (contourEdgeVisits T).length := ⟨0,hLen⟩
  have h := contourHeightAt_step T i (θ := 0) ⟨le_rfl,zero_le_one⟩
  have hFirst := (contourEdgeVisits_head_last T).1
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hLen] at hFirst
  have he : (contourEdgeVisits T).get i = ([],true) := Option.some.inj hFirst
  dsimp only at h
  rw [he] at h
  simpa [i] using h

private theorem finiteContourHeightPath_abs_le_four_leaves (t : FiniteTree) (s : I) :
    |finiteContourHeightPath t s| ≤ 4 * ((t.1.numLeaves : ℝ) + 1) := by
  let T := decode t.1 t.2
  let D := (contourEdgeVisits T).length
  let x := (D : ℝ) * (s : ℝ)
  have hX : x ∈ Icc (0 : ℝ) D := ⟨mul_nonneg (Nat.cast_nonneg D) s.property.1,by
    simpa only [x,mul_one] using mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg D)⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) D := ⟨le_rfl,Nat.cast_nonneg D⟩
  have hLip := (lipschitzOnWith_iff_dist_le_mul.mp (contourHeightAt_lipschitzOnWith T)) x hX 0 h0
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,contourHeightAt_origin,sub_zero,
    abs_of_nonneg hX.1] at hLip
  have hD : (D : ℝ) ≤ 4 * ((t.1.numLeaves : ℝ) + 1) := by
    change ((finiteContourEdgeVisits t).length : ℝ) ≤ _
    rw [finiteContourEdgeVisits_length]
    exact_mod_cast (by omega : 4 * t.1.numLeaves - 2 ≤ 4 * (t.1.numLeaves + 1))
  exact hLip.trans (hX.2.trans hD)

/-- At their own original vertical normalizations, the two full height
paths have a uniform splice error controlled by the actual removed leaf count. -/
theorem original_contour_splice_normalized_height_bound (t u : FiniteTree)
    (p : List Bool) (before block after : List (List Bool × Bool))
    (hFull : finiteContourEdgeVisits t = before ++ block ++ after)
    (hShort : finiteContourEdgeVisits u = before ++ [(p, true), (p, false)] ++ after)
    (hHead : block.head? = some (p, true)) (hLen : 2 ≤ block.length) :
    dist (finiteNormalizedContourHeight t) (finiteNormalizedContourHeight u) ≤
      (8 * ((t.1.numLeaves - u.1.numLeaves : ℕ) : ℝ) + 4) /
        Real.sqrt ((t.1.numLeaves : ℝ) + 1) := by
  have hLong := congrArg List.length hFull
  have hShort' := congrArg List.length hShort
  simp only [List.length_append,List.length_cons,List.length_nil,finiteContourEdgeVisits_length]
    at hLong hShort'
  have hT := t.1.numLeaves_pos
  have hU := u.1.numLeaves_pos
  have hGap : u.1.numLeaves ≤ t.1.numLeaves := by omega
  have hRemoved : block.length - 2 = 4 * (t.1.numLeaves - u.1.numLeaves) := by omega
  let n : ℝ := (t.1.numLeaves : ℝ) + 1
  let m : ℝ := (u.1.numLeaves : ℝ) + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hmn : m ≤ n := by dsimp [m,n]; exact_mod_cast Nat.add_le_add_right hGap 1
  have hN := Real.sqrt_pos.2 hn
  have hM := Real.sqrt_pos.2 hm
  have hS := Real.sqrt_le_sqrt hmn
  have hGapCast : ((t.1.numLeaves - u.1.numLeaves : ℕ) : ℝ) = n - m := by
    rw [Nat.cast_sub hGap]
    dsimp [n,m]
    ring
  have hA : 0 ≤ (Real.sqrt m)⁻¹ - (Real.sqrt n)⁻¹ := by
    exact sub_nonneg.mpr (inv_anti₀ hM hS)
  have hCoeff : 4 * m * ((Real.sqrt m)⁻¹ - (Real.sqrt n)⁻¹) ≤ 4*(n-m)/Real.sqrt n := by
    have hEq : 4 * m * ((Real.sqrt m)⁻¹ - (Real.sqrt n)⁻¹) =
        (4 * Real.sqrt m * (Real.sqrt n - Real.sqrt m))/Real.sqrt n := by
      field_simp [hM.ne',hN.ne']
      nlinarith [Real.sq_sqrt hm.le]
    rw [hEq]
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith [Real.sq_sqrt hm.le,Real.sq_sqrt hn.le,
      mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hS)]
  have hBound : 0 ≤ (8 * ((t.1.numLeaves - u.1.numLeaves : ℕ) : ℝ) + 4) /
        Real.sqrt ((t.1.numLeaves : ℝ) + 1) := by positivity
  apply (ContinuousMap.dist_le hBound).mpr
  intro s
  let a := finiteContourHeightPath t s
  let b := finiteContourHeightPath u s
  have hRaw := original_contour_splice_uniform_height_bound _ _ p before block after
    hFull hShort hHead hLen s
  have hRaw' : |a-b| ≤ 4*(n-m)+4 := by
    rw [hRemoved,Nat.cast_mul,Nat.cast_ofNat,hGapCast] at hRaw
    exact hRaw
  have hSmall : |b| ≤ 4*m := finiteContourHeightPath_abs_le_four_leaves u s
  rw [Real.dist_eq]
  change |(Real.sqrt n)⁻¹*a - (Real.sqrt m)⁻¹*b| ≤ _
  rw [show (Real.sqrt n)⁻¹*a - (Real.sqrt m)⁻¹*b =
    (Real.sqrt n)⁻¹*(a-b) - ((Real.sqrt m)⁻¹ - (Real.sqrt n)⁻¹)*b by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hN.le),abs_of_nonneg hA,hGapCast]
  calc
    _ ≤ (Real.sqrt n)⁻¹*(4*(n-m)+4) + ((Real.sqrt m)⁻¹ - (Real.sqrt n)⁻¹)*(4*m) :=
      add_le_add (mul_le_mul_of_nonneg_left hRaw' (inv_nonneg.mpr hN.le))
        (mul_le_mul_of_nonneg_left hSmall hA)
    _ ≤ (Real.sqrt n)⁻¹*(4*(n-m)+4) + 4*(n-m)/Real.sqrt n := by
      rw [mul_comm ((Real.sqrt m)⁻¹ - (Real.sqrt n)⁻¹)]
      exact add_le_add_right hCoeff _
    _ = _ := by change _ = (8*(n-m)+4)/Real.sqrt n; ring

end WP.V5.Brownian.BC
