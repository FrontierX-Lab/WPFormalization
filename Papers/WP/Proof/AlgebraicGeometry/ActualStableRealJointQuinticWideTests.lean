import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideLoop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideDouble

/-! The remaining fourteen four-point equations, with all string insertions removed. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant

variable (P : PsiTheory)

private def wide (L : List ℤ) : ℝ :=
  (2 * ((5 : ℕ) : ℝ) + L.length - 1) * defect P 5 (0 :: L) -
    defect P 4 (0 :: 0 :: 0 :: 0 :: L) / 12 - separating P L

private theorem reading (h : Quartic.FromFive) (m : ℤ) (d : List ℤ)
    (hm : 2 ≤ m) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ m)
    (ht : (m :: d).sum = 3 * (5 : ℤ) - 3 + (m :: d).length)
    (hr : (∃ i ∈ d, 3 ≤ i) ∨ (4 ≤ m ∧ 2 ≤ d.length)) :
    wide P ((m+1) :: d) = 0 := by
  let L := (m+1) :: d
  have hw : ∀ i ∈ L, 2 ≤ i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact (hd i hi).1
  have a := h 5 m d le_rfl hm hd ht hr
  have b := numerical_boundary P 5 (by decide) L hw
  change wide P L = 0
  rw [wide,separating,defect,mul_sub,b]
  change (2 * ((5 : ℕ) : ℝ) + L.length - 1) * geometricPsi 5 (0 :: L)
    = boundary geometricPsi 5 L at a
  rw [a]
  ring

set_option maxHeartbeats 4000000 in
-- Fourteen four-point specializations use twelve shared two-string reductions.
theorem wide_rows (h : Quartic.FromFive) :
    13 * (defect P 5 [9,3,2,2] +
      defect P 5 [10,2,2,2] +
      22 * defect P 5 [10,3,2]) -
    (defect P 4 [6,3,2,2] +
      4 * defect P 4 [7,2,2,2] +
      84 * defect P 4 [7,3,2] +
      310 * defect P 4 [8,2,2] +
      1182 * defect P 4 [8,3] +
      4528 * defect P 4 [9,2] +
      8862 * defect P 4 [10]) / 12 -
    ((defect P 4 [8,2,2] +
      34 * defect P 4 [9,2] +
      126 * defect P 4 [10]) / 24 +
      (defect P 4 [8,3] +
      2 * defect P 4 [9,2] +
      7 * defect P 4 [10]) / 6) = 0 ∧
    13 * (defect P 5 [8,4,2,2] +
      defect P 5 [9,3,2,2] +
      22 * defect P 5 [9,4,2]) -
    (defect P 4 [5,4,2,2] +
      4 * defect P 4 [6,3,2,2] +
      84 * defect P 4 [6,4,2] +
      6 * defect P 4 [7,2,2,2] +
      252 * defect P 4 [7,3,2] +
      1182 * defect P 4 [7,4] +
      289 * defect P 4 [8,2,2] +
      2364 * defect P 4 [8,3] +
      1870 * defect P 4 [9,2]) / 12 -
    ((defect P 4 [7,4] +
      2 * defect P 4 [8,3] +
      defect P 4 [9,2]) / 6) = 0 ∧
    13 * (defect P 5 [8,3,3,2] +
      2 * defect P 5 [9,3,2,2] +
      11 * defect P 5 [9,3,3]) -
    (defect P 4 [5,3,3,2] +
      8 * defect P 4 [6,3,2,2] +
      42 * defect P 4 [6,3,3] +
      12 * defect P 4 [7,2,2,2] +
      368 * defect P 4 [7,3,2] +
      484 * defect P 4 [8,2,2] +
      2164 * defect P 4 [8,3] +
      2660 * defect P 4 [9,2]) / 12 -
    ((defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      17 * defect P 4 [8,3] +
      25 * defect P 4 [9,2]) / 24 +
      (defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      17 * defect P 4 [8,3] +
      25 * defect P 4 [9,2]) / 24) = 0 ∧
    13 * (defect P 5 [7,5,2,2] +
      defect P 5 [8,4,2,2] +
      22 * defect P 5 [8,5,2]) -
    (5 * defect P 4 [5,4,2,2] +
      84 * defect P 4 [5,5,2] +
      6 * defect P 4 [6,3,2,2] +
      252 * defect P 4 [6,4,2] +
      1182 * defect P 4 [6,5] +
      4 * defect P 4 [7,2,2,2] +
      252 * defect P 4 [7,3,2] +
      2364 * defect P 4 [7,4] +
      93 * defect P 4 [8,2,2] +
      1182 * defect P 4 [8,3]) / 12 -
    ((defect P 4 [6,5] +
      2 * defect P 4 [7,4] +
      defect P 4 [8,3]) / 6) = 0 ∧
    13 * (defect P 5 [7,4,3,2] +
      defect P 5 [8,3,3,2] +
      defect P 5 [8,4,2,2] +
      11 * defect P 5 [8,4,3]) -
    (defect P 4 [4,4,3,2] +
      4 * defect P 4 [5,3,3,2] +
      4 * defect P 4 [5,4,2,2] +
      42 * defect P 4 [5,4,3] +
      18 * defect P 4 [6,3,2,2] +
      126 * defect P 4 [6,3,3] +
      184 * defect P 4 [6,4,2] +
      12 * defect P 4 [7,2,2,2] +
      531 * defect P 4 [7,3,2] +
      1082 * defect P 4 [7,4] +
      221 * defect P 4 [8,2,2] +
      1426 * defect P 4 [8,3]) / 12 -
    ((defect P 4 [6,4,2] +
      2 * defect P 4 [7,3,2] +
      17 * defect P 4 [7,4] +
      defect P 4 [8,2,2] +
      17 * defect P 4 [8,3]) / 24) = 0 ∧
    13 * (defect P 5 [7,3,3,3] +
      3 * defect P 5 [8,3,3,2]) -
    (defect P 4 [4,3,3,3] +
      12 * defect P 4 [5,3,3,2] +
      36 * defect P 4 [6,3,2,2] +
      174 * defect P 4 [6,3,3] +
      24 * defect P 4 [7,2,2,2] +
      696 * defect P 4 [7,3,2] +
      348 * defect P 4 [8,2,2] +
      1488 * defect P 4 [8,3]) / 12 -
    ((defect P 4 [6,3,3] +
      4 * defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      16 * defect P 4 [8,3]) / 24 +
      (defect P 4 [6,3,3] +
      4 * defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      16 * defect P 4 [8,3]) / 24 +
      (defect P 4 [6,3,3] +
      4 * defect P 4 [7,3,2] +
      2 * defect P 4 [8,2,2] +
      16 * defect P 4 [8,3]) / 24) = 0 ∧
    13 * (defect P 5 [6,6,2,2] +
      defect P 5 [7,5,2,2] +
      22 * defect P 5 [7,6,2]) -
    (10 * defect P 4 [5,4,2,2] +
      252 * defect P 4 [5,5,2] +
      5 * defect P 4 [6,3,2,2] +
      336 * defect P 4 [6,4,2] +
      3546 * defect P 4 [6,5] +
      defect P 4 [7,2,2,2] +
      84 * defect P 4 [7,3,2] +
      1182 * defect P 4 [7,4]) / 12 -
    ((3 * defect P 4 [6,5] +
      defect P 4 [7,4]) / 6) = 0 ∧
    13 * (defect P 5 [6,5,3,2] +
      defect P 5 [7,4,3,2] +
      defect P 5 [7,5,2,2] +
      11 * defect P 5 [7,5,3]) -
    (4 * defect P 4 [4,4,3,2] +
      7 * defect P 4 [5,3,3,2] +
      16 * defect P 4 [5,4,2,2] +
      168 * defect P 4 [5,4,3] +
      184 * defect P 4 [5,5,2] +
      16 * defect P 4 [6,3,2,2] +
      126 * defect P 4 [6,3,3] +
      368 * defect P 4 [6,4,2] +
      1082 * defect P 4 [6,5] +
      4 * defect P 4 [7,2,2,2] +
      235 * defect P 4 [7,3,2] +
      1082 * defect P 4 [7,4]) / 12 -
    ((defect P 4 [5,5,2] +
      2 * defect P 4 [6,4,2] +
      17 * defect P 4 [6,5] +
      defect P 4 [7,3,2] +
      17 * defect P 4 [7,4]) / 24) = 0 ∧
    13 * (defect P 5 [6,4,4,2] +
      2 * defect P 5 [7,4,3,2] +
      11 * defect P 5 [7,4,4]) -
    (9 * defect P 4 [4,4,3,2] +
      42 * defect P 4 [4,4,4] +
      12 * defect P 4 [5,3,3,2] +
      12 * defect P 4 [5,4,2,2] +
      252 * defect P 4 [5,4,3] +
      24 * defect P 4 [6,3,2,2] +
      252 * defect P 4 [6,3,3] +
      326 * defect P 4 [6,4,2] +
      6 * defect P 4 [7,2,2,2] +
      326 * defect P 4 [7,3,2] +
      688 * defect P 4 [7,4]) / 12 = 0 ∧
    13 * (defect P 5 [6,4,3,3] +
      defect P 5 [7,3,3,3] +
      2 * defect P 5 [7,4,3,2]) -
    (5 * defect P 4 [4,3,3,3] +
      8 * defect P 4 [4,4,3,2] +
      30 * defect P 4 [5,3,3,2] +
      12 * defect P 4 [5,4,2,2] +
      116 * defect P 4 [5,4,3] +
      48 * defect P 4 [6,3,2,2] +
      269 * defect P 4 [6,3,3] +
      232 * defect P 4 [6,4,2] +
      12 * defect P 4 [7,2,2,2] +
      422 * defect P 4 [7,3,2] +
      496 * defect P 4 [7,4]) / 12 -
    ((defect P 4 [5,4,3] +
      2 * defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      3 * defect P 4 [7,3,2] +
      8 * defect P 4 [7,4]) / 24 +
      (defect P 4 [5,4,3] +
      2 * defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      3 * defect P 4 [7,3,2] +
      8 * defect P 4 [7,4]) / 24) = 0 ∧
    13 * (defect P 5 [5,5,4,2] +
      defect P 5 [6,4,4,2] +
      defect P 5 [6,5,3,2] +
      11 * defect P 5 [6,5,4]) -
    (22 * defect P 4 [4,4,3,2] +
      126 * defect P 4 [4,4,4] +
      16 * defect P 4 [5,3,3,2] +
      23 * defect P 4 [5,4,2,2] +
      546 * defect P 4 [5,4,3] +
      163 * defect P 4 [5,5,2] +
      10 * defect P 4 [6,3,2,2] +
      126 * defect P 4 [6,3,3] +
      214 * defect P 4 [6,4,2] +
      344 * defect P 4 [6,5]) / 12 = 0 ∧
    13 * (defect P 5 [5,5,3,3] +
      defect P 5 [6,4,3,3] +
      2 * defect P 5 [6,5,3,2]) -
    (10 * defect P 4 [4,3,3,3] +
      24 * defect P 4 [4,4,3,2] +
      37 * defect P 4 [5,3,3,2] +
      36 * defect P 4 [5,4,2,2] +
      348 * defect P 4 [5,4,3] +
      232 * defect P 4 [5,5,2] +
      20 * defect P 4 [6,3,2,2] +
      125 * defect P 4 [6,3,3] +
      232 * defect P 4 [6,4,2] +
      496 * defect P 4 [6,5]) / 12 -
    ((3 * defect P 4 [5,4,3] +
      2 * defect P 4 [5,5,2] +
      defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      8 * defect P 4 [6,5]) / 24 +
      (3 * defect P 4 [5,4,3] +
      2 * defect P 4 [5,5,2] +
      defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2] +
      8 * defect P 4 [6,5]) / 24) = 0 ∧
    13 * (defect P 5 [5,4,4,3] +
      2 * defect P 5 [6,4,3,3] +
      defect P 5 [6,4,4,2]) -
    (20 * defect P 4 [4,3,3,3] +
      41 * defect P 4 [4,4,3,2] +
      58 * defect P 4 [4,4,4] +
      48 * defect P 4 [5,3,3,2] +
      24 * defect P 4 [5,4,2,2] +
      306 * defect P 4 [5,4,3] +
      30 * defect P 4 [6,3,2,2] +
      190 * defect P 4 [6,3,3] +
      190 * defect P 4 [6,4,2]) / 12 -
    ((defect P 4 [4,4,4] +
      4 * defect P 4 [5,4,3] +
      2 * defect P 4 [6,3,3] +
      2 * defect P 4 [6,4,2]) / 24) = 0 ∧
    13 * (defect P 5 [4,4,4,4] +
      3 * defect P 5 [5,4,4,3]) -
    (60 * defect P 4 [4,3,3,3] +
      102 * defect P 4 [4,4,3,2] +
      120 * defect P 4 [4,4,4] +
      36 * defect P 4 [5,3,3,2] +
      18 * defect P 4 [5,4,2,2] +
      222 * defect P 4 [5,4,3]) / 12 = 0 := by
  obtain ⟨sa,sb,sc,sd,se,sf,sg,sh,si,sj,sk,sl,sm,sn⟩ := wide_cut P h
  obtain ⟨ua,ub,uc,ud,ue,uf,ug,uh,ui,uj,uk,ul,um,un⟩ := wide_upper P
  obtain ⟨la,lb,lc,ld,le,lf,lg,lh,li,lj,lk,ll,lm,ln⟩ := wide_loop P
  obtain ⟨da,db,dc,dd,de,df,dg,dh,di,dj,dk,dl⟩ := wide_double P
  have ha : wide P [10, 3, 2, 2] = 0 :=
    reading P h 9 [3, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,ua,la,sa,dk,dl] at ha
  have hb : wide P [9, 4, 2, 2] = 0 :=
    reading P h 8 [4, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,ub,lb,sb,dj] at hb
  have hc : wide P [9, 3, 3, 2] = 0 :=
    reading P h 8 [3, 3, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,uc,lc,sc,di] at hc
  have hd : wide P [8, 5, 2, 2] = 0 :=
    reading P h 7 [5, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,ud,ld,sd,dh] at hd
  have he : wide P [8, 4, 3, 2] = 0 :=
    reading P h 7 [4, 3, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,ue,le,se,dg] at he
  have hf : wide P [8, 3, 3, 3] = 0 :=
    reading P h 7 [3, 3, 3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,uf,lf,sf,df] at hf
  have hg : wide P [7, 6, 2, 2] = 0 :=
    reading P h 6 [6, 2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,ug,lg,sg,de] at hg
  have hh : wide P [7, 5, 3, 2] = 0 :=
    reading P h 6 [5, 3, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,uh,lh,sh,dd] at hh
  have hi : wide P [7, 4, 4, 2] = 0 :=
    reading P h 6 [4, 4, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,ui,li,si] at hi
  have hj : wide P [7, 4, 3, 3] = 0 :=
    reading P h 6 [4, 3, 3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,uj,lj,sj,dc] at hj
  have hk : wide P [6, 5, 4, 2] = 0 :=
    reading P h 5 [5, 4, 2] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,uk,lk,sk] at hk
  have hl : wide P [6, 5, 3, 3] = 0 :=
    reading P h 5 [5, 3, 3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,ul,ll,sl,db] at hl
  have hm : wide P [6, 4, 4, 3] = 0 :=
    reading P h 5 [4, 4, 3] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,um,lm,sm,da] at hm
  have hn : wide P [5, 4, 4, 4] = 0 :=
    reading P h 4 [4, 4, 4] (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [wide,un,ln,sn] at hn
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hm,hn⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
