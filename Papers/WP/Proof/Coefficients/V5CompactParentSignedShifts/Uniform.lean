import Papers.WP.Proof.Coefficients.V5CompactParentSignedShifts.Signed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.CompactParent
open Set Filter WP.RandomGeometry

/-- Uniform same-parent actual signed coefficient ratio on the COMPLETE
compact saddle interval. The threshold precedes g,n, and forward shifts are
included. No compact-uniform error, variance or mean field is assumed. -/
theorem actual_parent_compact_signed_uniform (P : PsiTheory) (s : ℤ)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (η : ℝ) (hη : 0<η) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a b →
      |realCoeff (iteratedDeriv 1 (Phi P g)) (((((n-1 : ℕ) : ℤ)-s).toNat))/
        (primitiveSaddleX g n^s*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) - 1| ≤ η := by
  by_contra hbad
  push Not at hbad
  have hchoose (j : ℕ) : ∃ g n : ℕ, j+2≤g ∧ j+2≤n ∧ primitiveSaddleX g n∈Icc a b ∧
      η < |realCoeff (iteratedDeriv 1 (Phi P g)) (((((n-1 : ℕ) : ℤ)-s).toNat))/
        (primitiveSaddleX g n^s*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) - 1| := hbad (j+2)
  choose gs ns hgs hns hxs herr using hchoose
  have hg : Tendsto gs atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop c] with j hj
    have := hgs j
    omega
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop c] with j hj
    have := hns j
    omega
  have hgp : ∀ j, 1≤gs j := by intro j;have:=hgs j;omega
  have hnp : ∀ j, 2≤ns j := by intro j;have:=hns j;omega
  have ht := actual_parent_compact_signed_shift P gs ns hg hn hgp hnp a b ha hb hxs s
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht η hη).exists
  have hc : |realCoeff (iteratedDeriv 1 (Phi P (gs j))) (((((ns j-1 : ℕ) : ℤ)-s).toNat))/
      (primitiveSaddleX (gs j) (ns j)^s*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)) - 1| < η := by
    simpa only [Real.dist_eq] using hj
  exact (not_lt_of_ge hc.le) (herr j)

/-- The same fully proved compact uniform ratio in the ORIGINAL minimum-
size budget min(2g-1,n-1), with a positive threshold before all g,n. -/
theorem actual_parent_compact_signed_size_bound (P : PsiTheory) (s : ℤ)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (η : ℝ) (hη : 0<η) :
    ∃ M : ℝ, 0<M ∧ ∀ g n : ℕ,
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → primitiveSaddleX g n∈Icc a b →
      |realCoeff (iteratedDeriv 1 (Phi P g)) (((((n-1 : ℕ) : ℤ)-s).toNat))/
        (primitiveSaddleX g n^s*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) - 1| ≤ η := by
  obtain ⟨N,hbound⟩ := actual_parent_compact_signed_uniform P s a b ha hb η hη
  let M : ℝ := 2*(N : ℝ)+2
  have hM : 0<M := by dsimp only [M];positivity
  refine ⟨M,hM,?_⟩
  intro g n hsize hx
  have hgR : (N : ℝ)≤g := by
    have hh := hsize.trans (min_le_left _ _)
    dsimp only [M] at hh
    linarith
  have hnR : (N : ℝ)≤((n-1 : ℕ) : ℝ) := by
    have hh := hsize.trans (min_le_right _ _)
    dsimp only [M] at hh
    have : (0 : ℝ)≤N := Nat.cast_nonneg _
    linarith
  have hgN : N≤g := by exact_mod_cast hgR
  have hnN : N≤n-1 := by exact_mod_cast hnR
  exact hbound g n hgN (by omega) hx

/-- Actual source sequential consequence with ONLY eventual compact saddle
membership and diverging g,n. No artificial prefix completion or additional
center/variance/domain premise remains in this actual result. -/
theorem actual_parent_compact_signed_varying (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b) (s : ℤ) :
    Tendsto (fun j => realCoeff (iteratedDeriv 1 (Phi P (gs j))) (((((ns j-1 : ℕ) : ℤ)-s).toNat))/
      (primitiveSaddleX (gs j) (ns j)^s*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)))
      atTop (𝓝 (1 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨M,hbound⟩ := actual_parent_compact_signed_uniform P s a b ha hb (η/2) (half_pos hη)
  filter_upwards [hg.eventually_ge_atTop M,hn.eventually_ge_atTop M,hx] with j hgj hnj hxj
  rw [Real.dist_eq]
  exact (hbound _ _ hgj hnj hxj).trans_lt (half_lt_self hη)

end WP.V5.Stage1.CompactParent
