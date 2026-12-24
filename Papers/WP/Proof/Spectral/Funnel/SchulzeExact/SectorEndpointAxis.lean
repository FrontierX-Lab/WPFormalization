import Papers.WP.Proof.Geometry.NativePrimitiveCount.OrbitColumnLimits
import Papers.WP.Proof.Geometry.NativePrimitiveCount.BoundedEndpointAxis
import Papers.WP.Proof.Spectral.Funnel.PingPong.ReducedWordSectors

/-! Actual invariant axes which meet a fixed ball from uniform signed sector
estimates on their positive and negative iterates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.FunnelPingPongProof

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar

private abbrev orbit (g : SL(2, ℝ)) (positive : Bool) (n : ℕ) : ℍ :=
  (if positive then g else g⁻¹) ^ n • UpperHalfPlane.I

private theorem sectorA_column_bound (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (b s : Bool) (k : ℝ)
    (h : ∀ n : ℕ, k ≤ letterSign s * signedCoordinate true (orbit g b (n + 1)))
    (hFinite : conjugator g hg 1 (if b then 0 else 1) ≠ 0) :
    k ≤ letterSign s *
      (conjugator g hg 0 (if b then 0 else 1) / conjugator g hg 1 (if b then 0 else 1)) := by
  have ht := orbit_tendsto_column_ratio g hg UpperHalfPlane.I b hFinite
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  rw [Complex.ofReal_re] at hr
  apply ge_of_tendsto (hr.const_mul (letterSign s))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact h m

private theorem sectorB_column_bound (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (b s : Bool) (k : ℝ) (hk : 0 < k)
    (h : ∀ n : ℕ, k ≤ letterSign (!s) * signedCoordinate false (orbit g b (n + 1))) :
    let j : Fin 2 := if b then 0 else 1
    let P := conjugator g hg
    P 1 j ≠ 0 ∧ |P 0 j / P 1 j| ≤ k⁻¹ ∧
      0 ≤ letterSign s * (P 0 j / P 1 j) := by
  intro j P
  have H (n : ℕ) : k ≤ letterSign s * ((orbit g b (n + 1) : ℂ)⁻¹).re := by
    have hh := h n
    cases s <;> simpa [letterSign, signedCoordinate] using hh
  have hNorm (n : ℕ) : k ≤ ‖(orbit g b (n + 1) : ℂ)⁻¹‖ := by
    apply (H n).trans
    apply le_trans _ (Complex.abs_re_le_norm _)
    cases s
    · simpa [letterSign] using neg_le_abs (((orbit g b (n + 1) : ℂ)⁻¹).re)
    · simpa [letterSign] using le_abs_self (((orbit g b (n + 1) : ℂ)⁻¹).re)
  have hFinite : P 1 j ≠ 0 := by
    intro he
    have ht := (orbit_inv_tendsto_zero_of_column_infinite g hg UpperHalfPlane.I b he).norm
    have hBound : k ≤ ‖(0 : ℂ)‖ := ge_of_tendsto ht (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hNorm m)
    rw [norm_zero] at hBound
    exact (not_le.mpr hk) hBound
  refine ⟨hFinite, ?_, ?_⟩
  · have ht := (orbit_tendsto_column_ratio g hg UpperHalfPlane.I b hFinite).norm
    rw [Complex.norm_real] at ht
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := inv_anti₀ hk (hNorm m)
    simpa only [norm_inv, inv_inv] using hh
  · have ht := orbit_tendsto_column_ratio g hg UpperHalfPlane.I b hFinite
    have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
    rw [Complex.ofReal_re] at hr
    apply ge_of_tendsto (hr.const_mul (letterSign s))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := H m
    rw [Complex.inv_re, ← mul_div_assoc] at hh
    have hpos : 0 < Complex.normSq (orbit g b (m + 1) : ℂ) :=
      Complex.normSq_pos.mpr (orbit g b (m + 1)).ne_zero
    have h' := (le_div_iff₀ hpos).mp hh
    exact (mul_nonneg hk.le hpos.le).trans h'

private theorem conjugateAxis_meets_of_finite_gap (P : SL(2, ℝ)) {R : ℝ}
    (hR : ∀ x y : ℝ, ∀ hxy : x < y, (1 : ℝ) / 2 ≤ y - x →
      (|x| ≤ 1 ∨ |y| ≤ 1) →
      (range (conjugateAxis (endpointFrame x y hxy)) ∩ closedBall UpperHalfPlane.I R).Nonempty)
    (h0 : P 1 0 ≠ 0) (h1 : P 1 1 ≠ 0)
    (hGap : (1 : ℝ) / 2 ≤ |P 0 0 / P 1 0 - P 0 1 / P 1 1|)
    (hBound : |P 0 0 / P 1 0| ≤ 1 ∨ |P 0 1 / P 1 1| ≤ 1) :
    (range (conjugateAxis P) ∩ closedBall UpperHalfPlane.I R).Nonempty := by
  let x := P 0 0 / P 1 0
  let y := P 0 1 / P 1 1
  change (1 : ℝ) / 2 ≤ |x - y| at hGap
  rw [range_conjugateAxis_eq_of_finite_columns P h0 h1]
  by_cases hxy : x < y
  · have hg : (1 : ℝ) / 2 ≤ y - x := by rw [abs_of_neg (sub_neg.mpr hxy)] at hGap; linarith
    have hh := hR x y hxy hg hBound
    rwa [range_endpointFrame_axis x y hxy] at hh
  · have hyx : y < x := by
      have hh : 0 ≤ x - y := sub_nonneg.mpr (le_of_not_gt hxy)
      rw [abs_of_nonneg hh] at hGap
      linarith
    have hg : (1 : ℝ) / 2 ≤ x - y := by rw [abs_of_pos (sub_pos.mpr hyx)] at hGap; exact hGap
    have hh := hR y x hyx hg hBound.symm
    rw [range_endpointFrame_axis y x hyx] at hh
    rcases hh with ⟨z, hz, hBall⟩
    refine ⟨z, ?_, hBall⟩
    change (z.re - y) * (z.re - x) + z.im ^ 2 = 0 at hz
    change (z.re - x) * (z.re - y) + z.im ^ 2 = 0
    rwa [mul_comm (z.re - x) (z.re - y)]

private theorem gap_of_sector_bounds (x y : ℝ) (a b : Bool) (k l : ℝ)
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hx : k ≤ letterSign a * x) (hy : |y| ≤ l⁻¹) (hySign : 0 ≤ letterSign b * y)
    (h : a ≠ b ∨ 3 ≤ k ∨ 3 ≤ l) : (1 : ℝ) / 2 ≤ |x - y| := by
  have hX : k ≤ |x| := hx.trans (by cases a <;> simp [letterSign, le_abs_self, neg_le_abs])
  have hY : |y| ≤ 1 := hy.trans (inv_le_one_of_one_le₀ hl)
  rcases h with hSign | hDeep | hDeep
  · cases a <;> cases b <;> simp [letterSign] at hSign hx hySign
    · exact (show (1 : ℝ) / 2 ≤ -(x - y) by linarith).trans (neg_le_abs _)
    · exact (show (1 : ℝ) / 2 ≤ x - y by linarith).trans (le_abs_self _)
  · have hh := abs_sub_abs_le_abs_sub x y
    linarith only [hX, hY, hDeep, hh]
  · have hy' : |y| ≤ (3 : ℝ)⁻¹ := hy.trans (inv_anti₀ (by norm_num) hDeep)
    have hh := abs_sub_abs_le_abs_sub x y
    norm_num at hy'
    linarith only [hk, hX, hy', hh]

/-- A single original closed ball intersects every classified axis whose
opposite literal orbit tails meet the specified signed A and B sectors. -/
theorem exists_ball_meeting_axes_of_signed_sectors :
    ∃ R ≥ 0, ∀ (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
      (aSide aSign bSign : Bool) (k l : ℝ), 1 ≤ k → 1 ≤ l →
      (∀ n : ℕ, k ≤ letterSign aSign * signedCoordinate true (orbit g aSide (n + 1))) →
      (∀ n : ℕ, l ≤ letterSign (!bSign) * signedCoordinate false (orbit g (!aSide) (n + 1))) →
      (aSign ≠ bSign ∨ 3 ≤ k ∨ 3 ≤ l) →
      (range (hyperbolicAxis g hg) ∩ closedBall UpperHalfPlane.I R).Nonempty := by
  obtain ⟨R, hR, hDisk, hVertical⟩ := exists_compact_transversal_for_separated_endpoints
  refine ⟨R, hR, ?_⟩
  intro g hg side a b k l hk hl hA hB hEither
  let P := conjugator g hg
  change (range (conjugateAxis P) ∩ _).Nonempty
  have hb := sectorB_column_bound g hg (!side) b l (by linarith) hB
  have hY (y : ℝ) (hy : |y| ≤ l⁻¹) : |y| ≤ 1 := hy.trans (inv_le_one_of_one_le₀ hl)
  cases side
  · change P 1 0 ≠ 0 ∧ |P 0 0 / P 1 0| ≤ l⁻¹ ∧ 0 ≤ letterSign b * (P 0 0 / P 1 0) at hb
    by_cases hd : P 1 1 = 0
    · rw [range_conjugateAxis_eq_of_second_infinite P hd]
      exact hVertical _ (hY _ hb.2.1)
    · have ha := sectorA_column_bound g hg false a k hA hd
      have hGap := gap_of_sector_bounds _ _ a b k l hk hl ha hb.2.1 hb.2.2 hEither
      rw [abs_sub_comm] at hGap
      exact conjugateAxis_meets_of_finite_gap P hDisk hb.1 hd hGap (Or.inl (hY _ hb.2.1))
  · change P 1 1 ≠ 0 ∧ |P 0 1 / P 1 1| ≤ l⁻¹ ∧ 0 ≤ letterSign b * (P 0 1 / P 1 1) at hb
    by_cases hc : P 1 0 = 0
    · rw [range_conjugateAxis_eq_of_first_infinite P hc]
      exact hVertical _ (hY _ hb.2.1)
    · have ha := sectorA_column_bound g hg true a k hA hc
      have hGap := gap_of_sector_bounds _ _ a b k l hk hl ha hb.2.1 hb.2.2 hEither
      exact conjugateAxis_meets_of_finite_gap P hDisk hc hb.1 hGap (Or.inr (hY _ hb.2.1))

end WP.V5.Spectral.FunnelPingPongProof
