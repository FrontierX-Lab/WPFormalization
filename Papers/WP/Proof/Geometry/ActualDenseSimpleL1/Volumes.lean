import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Growth

/-! Actual fixed cusp removals at diverging genus and dense cusp ratio.
The original volume models and descending label factorials are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
namespace WP.V5.DenseSimple
open Set Filter WP.External WP.RandomGeometry

theorem saddle_dense (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto (fun i => primitiveSaddleX (gs i) (ns i)) atTop (𝓝 xCritical) := by
  have ht := WP.V5.DenseLeading.dense_sequential_transfer (univ : Set Unit) () (mem_univ _)
    (fun g n _ => primitiveSaddleX g n-xCritical)
    (fun n hn _ _ => by simpa only [sub_self] using
      ((WP.V5.DenseShifts.dense_saddle_tendsto_left n hn).mono_right
        nhdsWithin_le_nhds).sub_const xCritical)
    gs ns hg hd (fun _ => ()) (fun _ => mem_univ _)
  simpa only [zero_add,sub_add_cancel] using ht.add_const xCritical

theorem fixed_shift_volume_dense (P : PsiTheory) (s : ℕ) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto (fun i => (ns i : ℝ)^s*volumeModel P (gs i) (ns i-s)/
      volumeModel P (gs i) (ns i)) atTop (𝓝 ((xCritical/(2*Real.pi^2))^s)) := by
  have hRatio := WP.V5.DenseLeading.dense_sequential_transfer (univ : Set Unit) () (mem_univ _)
    (fun g n _ => (2*Real.pi^2*(n : ℝ)/primitiveSaddleX g n)^s*
      volumeModel P g (n-s)/volumeModel P g n-1)
    (fun n hn _ _ => by simpa only [sub_self] using
      (general_planar_fixed_volume_ratio P s n
        (WP.V5.DenseShifts.dense_cusps_tendsto n hn)).sub_const 1)
    gs ns hg hd (fun _ => ()) (fun _ => mem_univ _)
  have hr := hRatio.add_const 1
  simp only [zero_add,sub_add_cancel] at hr
  have hx := ((saddle_dense gs ns hg hd).div_const (2*Real.pi^2)).pow s
  have ht := hr.mul hx
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 1,
    (cusps_tendsto gs ns hg hd).eventually_ge_atTop 2] with i hgi hni
  have hp := (general_planar_saddle_mem (gs i) (ns i) hgi hni).1.ne'
  simp only [mul_pow,div_pow]
  field_simp [hp,Real.pi_ne_zero]

/-- All original ordered cusp labels are counted once; no exchange
divisor is introduced for the one- or two-cap attachment. -/
theorem labelled_root_volume_dense (P : PsiTheory) (K q : ℕ) (hqK : q ≤ K)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto (fun i => ((ns i).descFactorial K : ℝ)*volumeModel P (gs i) (ns i-K+q)/
      (volumeModel P (gs i) (ns i)*(ns i : ℝ)^q)) atTop
      (𝓝 ((xCritical/(2*Real.pi^2))^(K-q))) := by
  have hn := cusps_tendsto gs ns hg hd
  have ht := (pants_fixed_descFactorial_limit K ns hn).mul
    (fixed_shift_volume_dense P (K-q) gs ns hg hd)
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [hn.eventually_ge_atTop (max 1 K)] with i hi
  have hK : K ≤ ns i := (le_max_right _ _).trans hi
  have hN : (ns i : ℝ) ≠ 0 := by
    exact_mod_cast (show ns i≠0 by have h := (le_max_left _ _).trans hi;omega)
  have hs : ns i-K+q=ns i-(K-q) := by omega
  rw [hs]
  have hE : K=K-q+q := by omega
  conv_lhs => rw [hE,pow_add]
  simp only [Nat.sub_add_cancel hqK]
  field_simp [hN]

end WP.V5.DenseSimple
