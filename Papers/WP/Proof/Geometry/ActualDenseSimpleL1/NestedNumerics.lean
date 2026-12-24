import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Growth
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderNumericalBound

/-! Actual nested planar-pattern volume bounds at fixed physical lengths. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
namespace WP.V5.DenseSimple
open Set Filter WP.External WP.RandomGeometry

/-- The finite-type nested term retains its actual cusp-volume ratio.
Its physical box is fixed; the n^r denominator, rather than a shrinking
waist scale, supplies the missing power for every root degree d<r. -/
theorem nested_fixed_box_indexed (P : PsiTheory) (r a d : ℕ)
    (hd : d < r) (ha : r + d ≤ a) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun g => ((n g : ℝ)^a*volumeModel P g (n g-a+d)/
      volumeModel P g (n g))/(n g : ℝ)^r) atTop (𝓝 0) := by
  let C : ℝ := 2*Real.pi^2
  let B : ℝ := max 1 (xCritical/C)
  have hC : 0<C := by dsimp [C];positivity
  have hB : 0≤B := (by norm_num : (0 : ℝ)≤1).trans (le_max_left _ _)
  have hw : Tendsto (fun g => (n g : ℝ)^d/(n g : ℝ)^r *
      (primitiveSaddleX g (n g)/C)^(a-d)) atTop (𝓝 0) := by
    have ht := (planar_nonstar_power_ratio_tendsto r d hd n hn).mul_const (B^(a-d))
    simp only [zero_mul] at ht
    apply squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_ge_atTop (1 : ℕ),hn.eventually_ge_atTop 2] with g hg hng
      have hx := general_planar_saddle_mem g (n g) hg hng
      exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg hx.1.le hC.le) _)
    · filter_upwards [eventually_ge_atTop (1 : ℕ),hn.eventually_ge_atTop 2] with g hg hng
      have hx := general_planar_saddle_mem g (n g) hg hng
      have hb : primitiveSaddleX g (n g)/C≤B :=
        (div_le_div_of_nonneg_right hx.2.le hC.le).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hx.1.le hC.le) hb _)
        (by positivity)
  have ht := (general_planar_fixed_volume_ratio P (a-d) n hn).mul hw
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),hn.eventually_ge_atTop (max 2 a)] with g hg hng
  have hn2 : 2≤n g := (le_max_left _ _).trans hng
  have hna : a≤n g := (le_max_right _ _).trans hng
  have hx := (general_planar_saddle_mem g (n g) hg hn2).1.ne'
  have hN : (n g : ℝ)≠0 := by exact_mod_cast (show n g≠0 by omega)
  have hV := (diagonal_volume_pos_nonempty P g (n g) (by omega)
    (by unfold WP.Stable;omega)).ne'
  have hs : n g-a+d=n g-(a-d) := by omega
  rw [hs]
  have he : a=(a-d)+d := by omega
  dsimp only [C]
  rw [he]
  simp only [mul_pow,div_pow,pow_add,Nat.add_sub_cancel]
  field_simp [hx,hN,hV,Real.pi_ne_zero]

theorem nested_fixed_box_sequential (P : PsiTheory) (r a d : ℕ)
    (hd : d < r) (ha : r + d ≤ a) (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hDense : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto (fun i => ((ns i : ℝ)^a*volumeModel P (gs i) (ns i-a+d)/
      volumeModel P (gs i) (ns i))/(ns i : ℝ)^r) atTop (𝓝 0) := by
  exact WP.V5.DenseLeading.dense_sequential_transfer (univ : Set Unit) () (mem_univ _)
    (fun g n _ => ((n : ℝ)^a*volumeModel P g (n-a+d)/volumeModel P g n)/(n : ℝ)^r)
    (fun n hn _ _ => nested_fixed_box_indexed P r a d hd ha n
      (WP.V5.DenseShifts.dense_cusps_tendsto n hn)) gs ns hg hDense
    (fun _ => ()) (fun _ => mem_univ _)

/-- The complete existing finite nested-pattern majorant is o(n^r) on
EVERY fixed physical length box, with all its cusp budgets retained. -/
theorem nested_numerical_cusp_scale_zero (P : PsiTheory) (r K : ℕ) (L : ℝ)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hDense : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto (fun i => generalPlanarRemainderNumericalBound P (gs i) (ns i) r K L /
      (ns i : ℝ)^r) atTop (𝓝 0) := by
  have heach : ∀a∈Finset.range (K+1),∀d∈Finset.range r,
      Tendsto (fun i => (if r+d≤a then
        (ns i : ℝ)^a*volumeModel P (gs i) (ns i-a+d)/volumeModel P (gs i) (ns i)*
          (L^2/2)^r else 0)/(ns i : ℝ)^r) atTop (𝓝 0) := by
    intro a _ d hd
    by_cases ha : r+d≤a
    · have ht := (nested_fixed_box_sequential P r a d (Finset.mem_range.mp hd) ha
        gs ns hg hDense).mul_const ((L^2/2)^r)
      simp only [zero_mul] at ht
      simpa only [ite_eq_left ha,mul_div_right_comm] using ht
    · simpa only [ite_eq_right ha,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have ht := tendsto_finsetSum (Finset.range (K+1))
    (fun a ha => tendsto_finsetSum (Finset.range r) (fun d hd => heach a ha d hd))
  simp only [Finset.sum_const_zero] at ht
  have hm := ht.const_mul ((((r+1)^(2*r+K) : ℕ) : ℝ)*
    (Real.exp ((r : ℝ)*L)*(generalPlanarZeroVolumeCap P (K+2*r))^r))
  simp only [mul_zero] at hm
  apply hm.congr
  intro i
  simp only [generalPlanarRemainderNumericalBound,Finset.sum_div,mul_div_assoc]

end WP.V5.DenseSimple
