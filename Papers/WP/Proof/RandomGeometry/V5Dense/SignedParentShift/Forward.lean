import Papers.WP.Proof.RandomGeometry.V5Dense.SignedParentShift.DenseFixed

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SignedParentShift
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology

theorem parent_coefficient_pos (P : PsiTheory) (g n : ℕ)
    (hg : 1 ≤ g) (hn : 1 ≤ n) :
    0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
  rw [marked_one_realCoeff_volume, Nat.sub_add_cancel hn]
  exact div_pos (diagonal_volume_pos_nonempty P g n hn (by unfold Stable; omega))
    (by positivity)

/-- Exact inversion of the existing backward ratio at n+q. Both coefficients
are the actual Phi derivative coefficients; the saddle is recomputed at n+q. -/
theorem forward_shift_identity (P : PsiTheory) (g n q : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) :
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1+q) * primitiveSaddleX g n ^ q /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) =
    (primitiveSaddleX g n / primitiveSaddleX g (n+q)) ^ q /
      shiftedRatio P g (n+q) q := by
  have hx := (general_planar_saddle_mem g n hg hn).1.ne'
  have hxq := (general_planar_saddle_mem g (n+q) hg (by omega)).1.ne'
  have hc := (parent_coefficient_pos P g n hg (by omega)).ne'
  have hcq := (parent_coefficient_pos P g (n+q) hg (by omega)).ne'
  have ha : n+q-1 = n-1+q := by omega
  have hb : n+q-1-q = n-1 := by omega
  unfold shiftedRatio
  rw [hb, ha, div_pow]
  field_simp [hx,hxq,hc,hcq,ha]

/-- Fixed forward shifts at the actual parent saddle in the whole n/g→∞
regime. This closes the negative-shift cases a0-c<0 without truncation. -/
theorem fixed_forward_shift (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (q : ℕ) :
    Tendsto (fun g =>
      realCoeff (iteratedDeriv 1 (Phi P g)) (n g-1+q) * primitiveSaddleX g (n g) ^ q /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n g-1)) atTop (𝓝 1) := by
  have hnq := dense_add_nat n hn q
  have hx := (dense_saddle_tendsto_left n hn).mono_right nhdsWithin_le_nhds
  have hxq := (dense_saddle_tendsto_left (fun g => n g+q) hnq).mono_right nhdsWithin_le_nhds
  have hs := hx.div hxq Analysis.xCritical_pos_parameter.ne'
  rw [div_self Analysis.xCritical_pos_parameter.ne'] at hs
  have ht := (hs.pow q).div (fixed_backward_shift P (fun g => n g+q) hnq q) (by norm_num)
  simp only [one_pow,div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hng
  exact (forward_shift_identity P g (n g) q hg hng).symm

end WP.V5.Stage1.SignedParentShift
