import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastLoop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLastDouble

/-! The last eleven gluing equations, with all string insertions removed. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant

variable (P : PsiTheory)

private def lastEq (L : List ℤ) : ℝ :=
  (2 * ((5 : ℕ) : ℝ) + L.length - 1) * defect P 5 (0 :: L) -
    defect P 4 (0 :: 0 :: 0 :: 0 :: L) / 12 - separating P L

private theorem reading (h : Quartic.FromFive) (m : ℤ) (d : List ℤ)
    (hm : 2 ≤ m) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ m)
    (ht : (m :: d).sum = 3 * (5 : ℤ) - 3 + (m :: d).length)
    (hr : (∃ i ∈ d, 3 ≤ i) ∨ (4 ≤ m ∧ 2 ≤ d.length)) :
    lastEq P ((m+1) :: d) = 0 := by
  let L := (m+1) :: d
  have hw : ∀ i ∈ L, 2 ≤ i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact (hd i hi).1
  have a := h 5 m d le_rfl hm hd ht hr
  have b := numerical_boundary P 5 (by decide) L hw
  change lastEq P L = 0
  rw [lastEq,separating,defect,mul_sub,b]
  change (2 * ((5 : ℕ) : ℝ) + L.length - 1) * geometricPsi 5 (0 :: L)
    = boundary geometricPsi 5 L at a
  rw [a]
  ring

set_option maxHeartbeats 4500000 in
-- Eleven specializations, each with up to two distinct separating terms.
theorem last_rows (h : Quartic.FromFive) :
    14 * (defect P 5 [6,5,2,2,2] +
      defect P 5 [7,4,2,2,2] +
      36 * defect P 5 [7,5,2,2]) -
    (4 * defect P 4 [4,4,2,2,2] +
      7 * defect P 4 [5,3,2,2,2] +
      552 * defect P 4 [5,4,2,2] +
      4302 * defect P 4 [5,5,2] +
      4 * defect P 4 [6,2,2,2,2] +
      414 * defect P 4 [6,3,2,2] +
      8604 * defect P 4 [6,4,2] +
      26586 * defect P 4 [6,5] +
      148 * defect P 4 [7,2,2,2] +
      4302 * defect P 4 [7,3,2] +
      26586 * defect P 4 [7,4]) / 12 -
    ((defect P 4 [5,5,2] +
      2 * defect P 4 [6,4,2] +
      17 * defect P 4 [6,5] +
      defect P 4 [7,3,2] +
      17 * defect P 4 [7,4]) / 6 +
      (defect P 4 [5,5,2] +
      2 * defect P 4 [6,4,2] +
      17 * defect P 4 [6,5] +
      defect P 4 [7,3,2] +
      17 * defect P 4 [7,4]) / 6 +
      (defect P 4 [5,5,2] +
      2 * defect P 4 [6,4,2] +
      17 * defect P 4 [6,5] +
      defect P 4 [7,3,2] +
      17 * defect P 4 [7,4]) / 6) = 0 ∧
    14 * (defect P 5 [5,5,3,2,2] +
      defect P 5 [6,4,3,2,2] +
      defect P 5 [6,5,2,2,2] +
      24 * defect P 5 [6,5,3,2]) -
    (10 * defect P 4 [4,3,3,2,2] +
      12 * defect P 4 [4,4,2,2,2] +
      276 * defect P 4 [4,4,3,2] +
      21 * defect P 4 [5,3,2,2,2] +
      368 * defect P 4 [5,3,3,2] +
      1020 * defect P 4 [5,4,2,2] +
      4302 * defect P 4 [5,4,3] +
      5516 * defect P 4 [5,5,2] +
      4 * defect P 4 [6,2,2,2,2] +
      442 * defect P 4 [6,3,2,2] +
      1434 * defect P 4 [6,3,3] +
      5516 * defect P 4 [6,4,2] +
      12208 * defect P 4 [6,5]) / 12 -
    ((3 * defect P 4 [5,4,2,2] +
      38 * defect P 4 [5,5,2] +
      defect P 4 [6,3,2,2] +
      38 * defect P 4 [6,4,2] +
      160 * defect P 4 [6,5]) / 24 +
      (3 * defect P 4 [5,4,3] +
      2 * defect P 4 [5,5,2] +
      defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      8 * defect P 4 [6,5]) / 6) = 0 ∧
    14 * (defect P 5 [5,4,3,3,2] +
      defect P 5 [6,3,3,3,2] +
      2 * defect P 5 [6,4,3,2,2] +
      12 * defect P 5 [6,4,3,3]) -
    (4 * defect P 4 [3,3,3,3,2] +
      39 * defect P 4 [4,3,3,2,2] +
      184 * defect P 4 [4,3,3,3] +
      12 * defect P 4 [4,4,2,2,2] +
      404 * defect P 4 [4,4,3,2] +
      48 * defect P 4 [5,3,2,2,2] +
      987 * defect P 4 [5,3,3,2] +
      532 * defect P 4 [5,4,2,2] +
      2648 * defect P 4 [5,4,3] +
      12 * defect P 4 [6,2,2,2,2] +
      1018 * defect P 4 [6,3,2,2] +
      3071 * defect P 4 [6,3,3] +
      3260 * defect P 4 [6,4,2]) / 12 -
    ((defect P 4 [4,4,3,2] +
      2 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      19 * defect P 4 [5,4,3] +
      3 * defect P 4 [6,3,2,2] +
      19 * defect P 4 [6,3,3] +
      28 * defect P 4 [6,4,2]) / 24 +
      (defect P 4 [4,4,3,2] +
      2 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      19 * defect P 4 [5,4,3] +
      3 * defect P 4 [6,3,2,2] +
      19 * defect P 4 [6,3,3] +
      28 * defect P 4 [6,4,2]) / 24) = 0 ∧
    14 * (defect P 5 [4,4,4,3,2] +
      2 * defect P 5 [5,4,3,3,2] +
      defect P 5 [5,4,4,2,2] +
      12 * defect P 5 [5,4,4,3]) -
    (12 * defect P 4 [3,3,3,3,2] +
      92 * defect P 4 [4,3,3,2,2] +
      552 * defect P 4 [4,3,3,3] +
      28 * defect P 4 [4,4,2,2,2] +
      1424 * defect P 4 [4,4,3,2] +
      1324 * defect P 4 [4,4,4] +
      30 * defect P 4 [5,3,2,2,2] +
      762 * defect P 4 [5,3,3,2] +
      486 * defect P 4 [5,4,2,2] +
      3494 * defect P 4 [5,4,3]) / 12 -
    ((5 * defect P 4 [4,4,3,2] +
      19 * defect P 4 [4,4,4] +
      2 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      38 * defect P 4 [5,4,3]) / 24) = 0 ∧
    14 * (defect P 5 [4,4,3,3,3] +
      defect P 5 [5,3,3,3,3] +
      3 * defect P 5 [5,4,3,3,2]) -
    (46 * defect P 4 [3,3,3,3,2] +
      156 * defect P 4 [4,3,3,2,2] +
      627 * defect P 4 [4,3,3,3] +
      24 * defect P 4 [4,4,2,2,2] +
      768 * defect P 4 [4,4,3,2] +
      60 * defect P 4 [5,3,2,2,2] +
      1083 * defect P 4 [5,3,3,2] +
      384 * defect P 4 [5,4,2,2] +
      1836 * defect P 4 [5,4,3]) / 12 -
    ((3 * defect P 4 [4,3,3,3] +
      4 * defect P 4 [4,4,3,2] +
      5 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      18 * defect P 4 [5,4,3]) / 24 +
      (3 * defect P 4 [4,3,3,3] +
      4 * defect P 4 [4,4,3,2] +
      5 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      18 * defect P 4 [5,4,3]) / 24 +
      (3 * defect P 4 [4,3,3,3] +
      4 * defect P 4 [4,4,3,2] +
      5 * defect P 4 [5,3,3,2] +
      2 * defect P 4 [5,4,2,2] +
      18 * defect P 4 [5,4,3]) / 24) = 0 ∧
    14 * (defect P 5 [5,3,3,3,3] +
      4 * defect P 5 [6,3,3,3,2]) -
    (17 * defect P 4 [3,3,3,3,2] +
      72 * defect P 4 [4,3,3,2,2] +
      256 * defect P 4 [4,3,3,3] +
      96 * defect P 4 [5,3,2,2,2] +
      1536 * defect P 4 [5,3,3,2] +
      24 * defect P 4 [6,2,2,2,2] +
      1536 * defect P 4 [6,3,2,2] +
      3672 * defect P 4 [6,3,3]) / 12 -
    ((defect P 4 [4,3,3,3] +
      6 * defect P 4 [5,3,3,2] +
      6 * defect P 4 [6,3,2,2] +
      27 * defect P 4 [6,3,3]) / 24 +
      (defect P 4 [4,3,3,3] +
      6 * defect P 4 [5,3,3,2] +
      6 * defect P 4 [6,3,2,2] +
      27 * defect P 4 [6,3,3]) / 24 +
      (defect P 4 [4,3,3,3] +
      6 * defect P 4 [5,3,3,2] +
      6 * defect P 4 [6,3,2,2] +
      27 * defect P 4 [6,3,3]) / 24 +
      (defect P 4 [4,3,3,3] +
      6 * defect P 4 [5,3,3,2] +
      6 * defect P 4 [6,3,2,2] +
      27 * defect P 4 [6,3,3]) / 24) = 0 ∧
    14 * (defect P 5 [5,4,4,2,2] +
      2 * defect P 5 [6,4,3,2,2] +
      24 * defect P 5 [6,4,4,2]) -
    (20 * defect P 4 [4,3,3,2,2] +
      13 * defect P 4 [4,4,2,2,2] +
      644 * defect P 4 [4,4,3,2] +
      1434 * defect P 4 [4,4,4] +
      24 * defect P 4 [5,3,2,2,2] +
      552 * defect P 4 [5,3,3,2] +
      634 * defect P 4 [5,4,2,2] +
      5736 * defect P 4 [5,4,3] +
      6 * defect P 4 [6,2,2,2,2] +
      634 * defect P 4 [6,3,2,2] +
      2868 * defect P 4 [6,3,3] +
      4560 * defect P 4 [6,4,2]) / 12 -
    ((defect P 4 [4,4,4] +
      4 * defect P 4 [5,4,3] +
      2 * defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2]) / 6) = 0 ∧
    14 * (defect P 5 [6,4,3,2,2] +
      defect P 5 [7,3,3,2,2] +
      defect P 5 [7,4,2,2,2] +
      24 * defect P 5 [7,4,3,2]) -
    (5 * defect P 4 [4,3,3,2,2] +
      4 * defect P 4 [4,4,2,2,2] +
      92 * defect P 4 [4,4,3,2] +
      18 * defect P 4 [5,3,2,2,2] +
      276 * defect P 4 [5,3,3,2] +
      340 * defect P 4 [5,4,2,2] +
      1434 * defect P 4 [5,4,3] +
      12 * defect P 4 [6,2,2,2,2] +
      997 * defect P 4 [6,3,2,2] +
      2868 * defect P 4 [6,3,3] +
      5516 * defect P 4 [6,4,2] +
      381 * defect P 4 [7,2,2,2] +
      7796 * defect P 4 [7,3,2] +
      12208 * defect P 4 [7,4]) / 12 -
    ((defect P 4 [5,4,2,2] +
      2 * defect P 4 [6,3,2,2] +
      38 * defect P 4 [6,4,2] +
      defect P 4 [7,2,2,2] +
      38 * defect P 4 [7,3,2] +
      160 * defect P 4 [7,4]) / 24 +
      (defect P 4 [5,4,3] +
      2 * defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      3 * defect P 4 [7,3,2] +
      8 * defect P 4 [7,4]) / 6) = 0 ∧
    14 * (defect P 5 [6,3,3,3,2] +
      3 * defect P 5 [7,3,3,2,2] +
      12 * defect P 5 [7,3,3,3]) -
    (defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      46 * defect P 4 [4,3,3,3] +
      36 * defect P 4 [5,3,2,2,2] +
      606 * defect P 4 [5,3,3,2] +
      24 * defect P 4 [6,2,2,2,2] +
      1596 * defect P 4 [6,3,2,2] +
      3972 * defect P 4 [6,3,3] +
      660 * defect P 4 [7,2,2,2] +
      9780 * defect P 4 [7,3,2]) / 12 -
    ((defect P 4 [5,3,3,2] +
      4 * defect P 4 [6,3,2,2] +
      19 * defect P 4 [6,3,3] +
      2 * defect P 4 [7,2,2,2] +
      56 * defect P 4 [7,3,2]) / 24 +
      (defect P 4 [5,3,3,2] +
      4 * defect P 4 [6,3,2,2] +
      19 * defect P 4 [6,3,3] +
      2 * defect P 4 [7,2,2,2] +
      56 * defect P 4 [7,3,2]) / 24 +
      (defect P 4 [5,3,3,2] +
      4 * defect P 4 [6,3,2,2] +
      19 * defect P 4 [6,3,3] +
      2 * defect P 4 [7,2,2,2] +
      56 * defect P 4 [7,3,2]) / 24) = 0 ∧
    14 * (defect P 5 [7,3,3,2,2] +
      2 * defect P 5 [8,3,2,2,2] +
      24 * defect P 5 [8,3,3,2]) -
    (defect P 4 [4,3,3,2,2] +
      8 * defect P 4 [5,3,2,2,2] +
      92 * defect P 4 [5,3,3,2] +
      12 * defect P 4 [6,2,2,2,2] +
      680 * defect P 4 [6,3,2,2] +
      1434 * defect P 4 [6,3,3] +
      808 * defect P 4 [7,2,2,2] +
      11032 * defect P 4 [7,3,2] +
      8776 * defect P 4 [8,2,2] +
      24416 * defect P 4 [8,3]) / 12 -
    ((defect P 4 [6,3,2,2] +
      2 * defect P 4 [7,2,2,2] +
      38 * defect P 4 [7,3,2] +
      47 * defect P 4 [8,2,2] +
      160 * defect P 4 [8,3]) / 24 +
      (defect P 4 [6,3,2,2] +
      2 * defect P 4 [7,2,2,2] +
      38 * defect P 4 [7,3,2] +
      47 * defect P 4 [8,2,2] +
      160 * defect P 4 [8,3]) / 24 +
      (defect P 4 [6,3,3] +
      4 * defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      16 * defect P 4 [8,3]) / 6) = 0 ∧
    15 * (defect P 5 [3,3,3,3,3,3] +
      5 * defect P 5 [4,3,3,3,3,2]) -
    (360 * defect P 4 [3,3,3,2,2,2] +
      3375 * defect P 4 [3,3,3,3,2] +
      120 * defect P 4 [4,3,2,2,2,2] +
      4200 * defect P 4 [4,3,3,2,2] +
      7400 * defect P 4 [4,3,3,3]) / 12 -
    ((9 * defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      40 * defect P 4 [4,3,3,3]) / 24 +
      (9 * defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      40 * defect P 4 [4,3,3,3]) / 24 +
      (9 * defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      40 * defect P 4 [4,3,3,3]) / 24 +
      (9 * defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      40 * defect P 4 [4,3,3,3]) / 24 +
      (9 * defect P 4 [3,3,3,3,2] +
      12 * defect P 4 [4,3,3,2,2] +
      40 * defect P 4 [4,3,3,3]) / 24) = 0 := by
  obtain ⟨sa,sb,sc,sd,se,sf,sg,sh,si,sj,sk⟩ := last_cut P h
  obtain ⟨ua,ub,uc,ud,ue,uf,ug,uh,ui,uj,uk⟩ := last_upper P
  obtain ⟨la,lb,lc,ld,le,lf,lg,lh,li,lj,lk⟩ := last_loop P
  obtain ⟨da,db,dc,dd,de,df,dg,dh,di,dj,dk,dl,dm,dn⟩ := last_double P
  have ha : lastEq P [7, 5, 2, 2, 2] = 0 :=
    reading P h 6 [5, 2, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,ua,la,sa,da] at ha
  have hb : lastEq P [6, 5, 3, 2, 2] = 0 :=
    reading P h 5 [5, 3, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,ub,lb,sb,db,dc] at hb
  have hc : lastEq P [6, 4, 3, 3, 2] = 0 :=
    reading P h 5 [4, 3, 3, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,uc,lc,sc,dd] at hc
  have hd : lastEq P [5, 4, 4, 3, 2] = 0 :=
    reading P h 4 [4, 4, 3, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,ud,ld,sd,de] at hd
  have he : lastEq P [5, 4, 3, 3, 3] = 0 :=
    reading P h 4 [4, 3, 3, 3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,ue,le,se,df] at he
  have hf : lastEq P [6, 3, 3, 3, 3] = 0 :=
    reading P h 5 [3, 3, 3, 3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,uf,lf,sf,dg] at hf
  have hg : lastEq P [6, 4, 4, 2, 2] = 0 :=
    reading P h 5 [4, 4, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,ug,lg,sg,dh] at hg
  have hh : lastEq P [7, 4, 3, 2, 2] = 0 :=
    reading P h 6 [4, 3, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,uh,lh,sh,di,dj] at hh
  have hi : lastEq P [7, 3, 3, 3, 2] = 0 :=
    reading P h 6 [3, 3, 3, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,ui,li,si,dk] at hi
  have hj : lastEq P [8, 3, 3, 2, 2] = 0 :=
    reading P h 7 [3, 3, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,uj,lj,sj,dl,dm] at hj
  have hk : lastEq P [4, 3, 3, 3, 3, 3] = 0 :=
    reading P h 3 [3, 3, 3, 3, 3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [lastEq,uk,lk,sk,dn] at hk
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
