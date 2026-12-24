import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticCuts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLoop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticUpper

/-! Sixteen short gluing equations from the unmodified genus-five interface. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

private def equation (L : List ℤ) : ℝ :=
  (2 * ((5 : ℕ) : ℝ) + L.length - 1) * defect P 5 (0 :: L) -
    defect P 4 (0 :: 0 :: 0 :: 0 :: L) / 12 - separating P L

/-- The geometric discrepancy, measured directly on the genus-five atlas. -/
def residual (L : List ℤ) : ℝ :=
  (2 * (5 : ℝ) + L.length - 1) * geometricPsi 5 (0 :: L) - boundary geometricPsi 5 L

private theorem comparison (L : List ℤ) (hw : ∀ i ∈ L, 2 ≤ i) :
    equation P L = residual L := by
  have b := numerical_boundary P 5 (by decide) L hw
  rw [equation,separating,defect,mul_sub,b,residual]
  push_cast
  ring

private theorem test (h : Quartic.FromFive) (m : ℤ) (d : List ℤ)
    (hm : 2 ≤ m) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ m)
    (ht : (m :: d).sum = 3 * (5 : ℤ) - 3 + (m :: d).length)
    (hr : (∃ i ∈ d, 3 ≤ i) ∨ (4 ≤ m ∧ 2 ≤ d.length)) :
    residual ((m+1) :: d) = 0 := by
  have a := h 5 m d le_rfl hm hd ht hr
  simpa [residual,sub_eq_zero] using a

def ShortReadings (r : List ℤ → ℝ) : Prop :=
    12 * (defect P 5 [5,5,5] +
      2 * defect P 5 [6,5,4]) -
    (12 * defect P 4 [4,4,4] +
      44 * defect P 4 [5,4,3] +
      9 * defect P 4 [5,5,2] +
      6 * defect P 4 [6,3,3] +
      8 * defect P 4 [6,4,2] +
      16 * defect P 4 [6,5]) / 12 -
    ((defect P 3 [4, 4] + defect P 3 [5, 3]) / 576) = r [6, 5, 5] ∧
    12 * (defect P 5 [6,5,4] +
      defect P 5 [7,4,4] +
      defect P 5 [7,5,3]) -
    (4 * defect P 4 [4,4,4] +
      23 * defect P 4 [5,4,3] +
      6 * defect P 4 [5,5,2] +
      12 * defect P 4 [6,3,3] +
      16 * defect P 4 [6,4,2] +
      33 * defect P 4 [6,5] +
      10 * defect P 4 [7,3,2] +
      41 * defect P 4 [7,4]) / 12 = r [7, 5, 4] ∧
    12 * (defect P 5 [6,6,3] +
      defect P 5 [7,5,3] +
      defect P 5 [7,6,2]) -
    (10 * defect P 4 [5,4,3] +
      12 * defect P 4 [5,5,2] +
      5 * defect P 4 [6,3,3] +
      16 * defect P 4 [6,4,2] +
      156 * defect P 4 [6,5] +
      5 * defect P 4 [7,3,2] +
      52 * defect P 4 [7,4]) / 12 -
    ((3 * defect P 4 [6, 5] + defect P 4 [7, 4]) / 24 + defect P 3 [5, 3] / 1152) = r [7, 6, 3] ∧
    12 * (defect P 5 [7,4,4] +
      2 * defect P 5 [8,4,3]) -
    (defect P 4 [4,4,4] +
      8 * defect P 4 [5,4,3] +
      12 * defect P 4 [6,3,3] +
      12 * defect P 4 [6,4,2] +
      24 * defect P 4 [7,3,2] +
      66 * defect P 4 [7,4] +
      6 * defect P 4 [8,2,2] +
      66 * defect P 4 [8,3]) / 12 = r [8, 4, 4] ∧
    12 * (defect P 5 [7,5,3] +
      defect P 5 [8,4,3] +
      defect P 5 [8,5,2]) -
    (5 * defect P 4 [5,4,3] +
      4 * defect P 4 [5,5,2] +
      6 * defect P 4 [6,3,3] +
      12 * defect P 4 [6,4,2] +
      52 * defect P 4 [6,5] +
      16 * defect P 4 [7,3,2] +
      104 * defect P 4 [7,4] +
      4 * defect P 4 [8,2,2] +
      60 * defect P 4 [8,3]) / 12 -
    ((defect P 4 [6, 5] + 2 * defect P 4 [7, 4] + defect P 4 [8, 3]) / 24) = r [8, 5, 3] ∧
    12 * (defect P 5 [7,6,2] +
      defect P 5 [8,5,2] +
      10 * defect P 5 [8,6]) -
    (4 * defect P 4 [5,5,2] +
      7 * defect P 4 [6,4,2] +
      152 * defect P 4 [6,5] +
      4 * defect P 4 [7,3,2] +
      114 * defect P 4 [7,4] +
      defect P 4 [8,2,2] +
      38 * defect P 4 [8,3]) / 12 = r [8, 6, 2] ∧
    12 * (defect P 5 [8,4,3] +
      defect P 5 [9,3,3] +
      defect P 5 [9,4,2]) -
    (defect P 4 [5,4,3] +
      4 * defect P 4 [6,3,3] +
      4 * defect P 4 [6,4,2] +
      18 * defect P 4 [7,3,2] +
      52 * defect P 4 [7,4] +
      12 * defect P 4 [8,2,2] +
      137 * defect P 4 [8,3] +
      85 * defect P 4 [9,2]) / 12 -
    ((defect P 4 [7, 4] + 2 * defect P 4 [8, 3]) / 24) = r [9, 4, 3] ∧
    12 * (defect P 5 [8,5,2] +
      defect P 5 [9,4,2] +
      10 * defect P 5 [9,5]) -
    (defect P 4 [5,5,2] +
      4 * defect P 4 [6,4,2] +
      38 * defect P 4 [6,5] +
      6 * defect P 4 [7,3,2] +
      114 * defect P 4 [7,4] +
      4 * defect P 4 [8,2,2] +
      114 * defect P 4 [8,3] +
      46 * defect P 4 [9,2]) / 12 = r [9, 5, 2] ∧
    11 * (defect P 5 [8,6] +
      defect P 5 [9,5]) -
    (5 * defect P 4 [6,5] +
      6 * defect P 4 [7,4] +
      4 * defect P 4 [8,3] +
      defect P 4 [9,2]) / 12 = r [9, 6] ∧
    12 * (defect P 5 [9,3,3] +
      2 * defect P 5 [10,3,2]) -
    (defect P 4 [6,3,3] +
      8 * defect P 4 [7,3,2] +
      12 * defect P 4 [8,2,2] +
      104 * defect P 4 [8,3] +
      208 * defect P 4 [9,2] +
      392 * defect P 4 [10]) / 12 -
    (defect P 4 [8, 3] / 12) = r [10, 3, 3] ∧
    12 * (defect P 5 [9,4,2] +
      defect P 5 [10,3,2] +
      10 * defect P 5 [10,4]) -
    (defect P 4 [6,4,2] +
      4 * defect P 4 [7,3,2] +
      38 * defect P 4 [7,4] +
      6 * defect P 4 [8,2,2] +
      114 * defect P 4 [8,3] +
      147 * defect P 4 [9,2] +
      273 * defect P 4 [10]) / 12 = r [10, 4, 2] ∧
    11 * (defect P 5 [9,5] +
      defect P 5 [10,4]) -
    (defect P 4 [6,5] +
      4 * defect P 4 [7,4] +
      6 * defect P 4 [8,3] +
      4 * defect P 4 [9,2] +
      7 * defect P 4 [10]) / 12 = r [10, 5] ∧
    12 * (defect P 5 [10,3,2] +
      defect P 5 [11,2,2] +
      10 * defect P 5 [11,3]) -
    (defect P 4 [7,3,2] +
      4 * defect P 4 [8,2,2] +
      38 * defect P 4 [8,3] +
      166 * defect P 4 [9,2] +
      864 * defect P 4 [10]) / 12 = r [11, 3, 2] ∧
    11 * (defect P 5 [10,4] +
      defect P 5 [11,3]) -
    (defect P 4 [7,4] +
      4 * defect P 4 [8,3] +
      6 * defect P 4 [9,2] +
      29 * defect P 4 [10]) / 12 = r [11, 4] ∧
    12 * (defect P 5 [11,2,2] +
      20 * defect P 5 [12,2]) -
    (defect P 4 [8,2,2] +
      76 * defect P 4 [9,2] +
      954 * defect P 4 [10]) / 12 = r [12, 2, 2] ∧
    11 * (defect P 5 [11,3] +
      defect P 5 [12,2]) -
    (defect P 4 [8,3] +
      4 * defect P 4 [9,2] +
      46 * defect P 4 [10]) / 12 = r [12, 3]

set_option maxHeartbeats 3000000 in
-- The substitutions for the sixteen loop, upper and separating terms are elaborated together.
theorem short_residuals : ShortReadings P residual := by
  obtain ⟨sa,sb,sc,sd,se,sf,sg,sh,si,sj,sk,sl,sm,sn,so,sp⟩ := cut_rows P
  obtain ⟨ua,ub,uc,ud,ue,uf,ug,uh,ui,uj,uk,ul,um,un,uo,up⟩ := upper_rows P
  obtain ⟨la,lb,lc,ld,le,lf,lg,lh,li,lj,lk,ll,lm,ln,lo,lp⟩ := loop_rows P
  have ha := comparison P [6, 5, 5] (by norm_num)
  norm_num [equation,ua,la,sa] at ha
  have hb := comparison P [7, 5, 4] (by norm_num)
  norm_num [equation,ub,lb,sb] at hb
  have hc := comparison P [7, 6, 3] (by norm_num)
  norm_num [equation,uc,lc,sc] at hc
  have hd := comparison P [8, 4, 4] (by norm_num)
  norm_num [equation,ud,ld,sd] at hd
  have he := comparison P [8, 5, 3] (by norm_num)
  norm_num [equation,ue,le,se] at he
  have hf := comparison P [8, 6, 2] (by norm_num)
  norm_num [equation,uf,lf,sf] at hf
  have hg := comparison P [9, 4, 3] (by norm_num)
  norm_num [equation,ug,lg,sg] at hg
  have hh := comparison P [9, 5, 2] (by norm_num)
  norm_num [equation,uh,lh,sh] at hh
  have hi := comparison P [9, 6] (by norm_num)
  norm_num [equation,ui,li,si] at hi
  have hj := comparison P [10, 3, 3] (by norm_num)
  norm_num [equation,uj,lj,sj] at hj
  have hk := comparison P [10, 4, 2] (by norm_num)
  norm_num [equation,uk,lk,sk] at hk
  have hl := comparison P [10, 5] (by norm_num)
  norm_num [equation,ul,ll,sl] at hl
  have hm := comparison P [11, 3, 2] (by norm_num)
  norm_num [equation,um,lm,sm] at hm
  have hn := comparison P [11, 4] (by norm_num)
  norm_num [equation,un,ln,sn] at hn
  have ho := comparison P [12, 2, 2] (by norm_num)
  norm_num [equation,uo,lo,so] at ho
  have hp := comparison P [12, 3] (by norm_num)
  norm_num [equation,up,lp,sp] at hp
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hm,hn,ho,hp⟩

theorem residuals_zero (h : Quartic.FromFive) :
    residual [6, 5, 5] = 0 ∧
    residual [7, 5, 4] = 0 ∧
    residual [7, 6, 3] = 0 ∧
    residual [8, 4, 4] = 0 ∧
    residual [8, 5, 3] = 0 ∧
    residual [8, 6, 2] = 0 ∧
    residual [9, 4, 3] = 0 ∧
    residual [9, 5, 2] = 0 ∧
    residual [9, 6] = 0 ∧
    residual [10, 3, 3] = 0 ∧
    residual [10, 4, 2] = 0 ∧
    residual [10, 5] = 0 ∧
    residual [11, 3, 2] = 0 ∧
    residual [11, 4] = 0 ∧
    residual [12, 2, 2] = 0 ∧
    residual [12, 3] = 0 := by
  exact ⟨test h 5 [5, 5] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 6 [5, 4] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 6 [6, 3] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 7 [4, 4] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 7 [5, 3] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 7 [6, 2] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 8 [4, 3] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 8 [5, 2] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 8 [6] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 9 [3, 3] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 9 [4, 2] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 9 [5] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 10 [3, 2] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 10 [4] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 11 [2, 2] (by decide) (by norm_num) (by norm_num) (by norm_num),
    test h 11 [3] (by decide) (by norm_num) (by norm_num) (by norm_num)⟩

theorem short_rows (h : Quartic.FromFive) : ShortReadings P (fun _ => 0) := by
  have eqs := short_residuals P
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩ := residuals_zero h
  unfold ShortReadings at eqs
  rw [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p] at eqs
  exact eqs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
