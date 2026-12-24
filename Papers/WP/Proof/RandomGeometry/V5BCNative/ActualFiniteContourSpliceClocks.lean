import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight

/-! Clock and uniform height estimates for a finite physical DFS splice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry

private theorem contourHeightAt_unit_step (T : AngleTree)
    (i : Fin (contourEdgeVisits T).length) {x y : ℝ}
    (hx : x ∈ Icc (i.val : ℝ) (i.val + 1 : ℝ))
    (hy : y ∈ Icc (i.val : ℝ) (i.val + 1 : ℝ)) :
    |contourHeightAt T x - contourHeightAt T y| = |x - y| := by
  let x' := x - i.val
  let y' := y - i.val
  have hx' : x' ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x']; linarith [hx.1],by dsimp [x']; linarith [hx.2]⟩
  have hy' : y' ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [y']; linarith [hy.1],by dsimp [y']; linarith [hy.2]⟩
  have hxEq : (i.val : ℝ) + x' = x := by dsimp [x']; ring
  have hyEq : (i.val : ℝ) + y' = y := by dsimp [y']; ring
  have hX := contourHeightAt_step T i hx'
  have hY := contourHeightAt_step T i hy'
  dsimp only at hX hY
  rw [hxEq] at hX
  rw [hyEq] at hY
  rw [hX,hY]
  split
  · congr 1
    dsimp [x',y']
    ring
  · rw [show ((((contourEdgeVisits T).get i).1.length : ℝ) + (1 - x')) -
        ((((contourEdgeVisits T).get i).1.length : ℝ) + (1 - y')) = -(x-y) by
      dsimp [x',y']; ring,abs_neg]

/-- The original unit-speed DFS height is one-Lipschitz on its whole
physical clock, including the actual turning times. -/
theorem contourHeightAt_lipschitzOnWith (T : AngleTree) :
    LipschitzOnWith 1 (contourHeightAt T) (Icc (0 : ℝ) ((contourEdgeVisits T).length : ℝ)) := by
  let D := (contourEdgeVisits T).length
  have hOrdered (n : ℕ) (hn : n ≤ D) (x y : ℝ)
      (hx : x ∈ Icc (0 : ℝ) n) (hy : y ∈ Icc (0 : ℝ) n) (hxy : x ≤ y) :
      |contourHeightAt T x - contourHeightAt T y| ≤ y - x := by
    induction n generalizing x y with
    | zero =>
      have hx' : x = 0 := le_antisymm (by simpa using hx.2) hx.1
      have hy' : y = 0 := le_antisymm (by simpa using hy.2) hy.1
      simp [hx',hy']
    | succ n ih =>
      have hn' : n < D := by omega
      let i : Fin D := ⟨n,hn'⟩
      have hy' : y ≤ (n : ℝ) + 1 := by exact_mod_cast hy.2
      by_cases hYn : y ≤ (n : ℝ)
      · exact ih (by omega) x y ⟨hx.1,hxy.trans hYn⟩ ⟨hy.1,hYn⟩ hxy
      by_cases hXn : x ≤ (n : ℝ)
      · have hA := ih (by omega) x (n : ℝ) ⟨hx.1,hXn⟩ ⟨by positivity,le_rfl⟩ hXn
        have hB := contourHeightAt_unit_step T i (x := n) (y := y)
          ⟨le_rfl,by simp [i]⟩ ⟨le_of_not_ge hYn,hy'⟩
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hYn))] at hB
        calc
          _ = |(contourHeightAt T x - contourHeightAt T n) +
              (contourHeightAt T n - contourHeightAt T y)| := by congr 1; ring
          _ ≤ |contourHeightAt T x - contourHeightAt T n| +
              |contourHeightAt T n - contourHeightAt T y| := abs_add_le ..
          _ ≤ y - x := by linarith
      · rw [contourHeightAt_unit_step T i ⟨le_of_not_ge hXn,hxy.trans hy'⟩
            ⟨le_of_not_ge hYn,hy'⟩,abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using hOrdered D le_rfl x y hx hy h
  · rw [abs_sub_comm (contourHeightAt T x),abs_of_nonneg (sub_nonneg.mpr h)]
    exact hOrdered D le_rfl y x hy hx h

/-- A shift by no more than the removed visit budget changes normalized
clock time by at most that budget divided by the original visit count. -/
theorem original_contour_splice_clock_error {S M x a : ℝ}
    (hS : 0 < S) (hM : 0 ≤ M) (hx : x ∈ Icc (0 : ℝ) S) (ha : a ∈ Icc (0 : ℝ) M) :
    |(x+a)/(S+M) - x/S| ≤ M/(S+M) := by
  have hFull : 0 < S + M := by linarith
  have he : (x+a)/(S+M) - x/S = (a - x/S*M)/(S+M) := by field_simp; ring
  rw [he,abs_div,abs_of_nonneg hFull.le]
  apply div_le_div_of_nonneg_right _ hFull.le
  have h0 : 0 ≤ x / S * M := mul_nonneg (div_nonneg hx.1 hS.le) hM
  have h1 : x / S * M ≤ M := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (div_le_one hS |>.2 hx.2) hM
  exact abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩

end WP.V5.Brownian.BC
