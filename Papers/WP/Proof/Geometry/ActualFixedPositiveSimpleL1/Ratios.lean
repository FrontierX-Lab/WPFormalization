import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedActualCuspRemoval
import Papers.WP.Proof.RandomGeometry.PantsFixedOrderAsymptotics
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.NestedNumerics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v
namespace WP.V5.PositiveFixedSimple
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

/-- Fixed-genus backward volume ratio with the exact power of the ORIGINAL
cusp count. The genus may be zero; the number removed is fixed. -/
theorem power_cusp_removal (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * volumeModel P g (n-k) / volumeModel P g n)
      atTop (𝓝 ((xCritical/(2*Real.pi^2))^k)) := by
  have ht := (fixed_actual_k_cusp_removal P G g k).div
    (pants_fixed_descFactorial_limit k id tendsto_id) one_ne_zero
  simp only [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (k+3)] with n hn
  have hD : (n.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ n)).ne'
  dsimp only [Pi.div_apply, id] at *
  rw [WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold WP.Stable;omega),
    WP.Geometry.cuspVolume_eq_volumeModel P G g (n-k) (by unfold WP.Stable;omega)]
  field_simp

/-- The exact two-leaf labelled root prefactor at any fixed genus. -/
theorem two_leaf_root_prefactor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g a : ℕ) (ha : 2 ≤ a) :
    Tendsto (fun n : ℕ => (n.descFactorial a : ℝ) * volumeModel P g (n-a+2) /
      (volumeModel P g n * (n : ℝ)^2)) atTop
      (𝓝 ((xCritical/(2*Real.pi^2))^(a-2))) := by
  have hF := (pants_fixed_descFactorial_limit a id tendsto_id).div
    (pants_fixed_descFactorial_limit (a-2) id tendsto_id) one_ne_zero
  simp only [div_one] at hF
  have ht := (fixed_actual_k_cusp_removal P G g (a-2)).mul hF
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (a+3)] with n hn
  have hD : (n.descFactorial (a-2) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : a-2 ≤ n)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp only [Pi.div_apply, id] at *
  rw [WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold WP.Stable;omega),
    WP.Geometry.cuspVolume_eq_volumeModel P G g (n-(a-2)) (by unfold WP.Stable;omega),
    show n-(a-2)=n-a+2 by omega]
  have hpow : (n : ℝ)^a=(n : ℝ)^(a-2)*(n : ℝ)^2 := by
    rw [←pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp

/-- Every fixed nested pattern loses a genuine power of n. No growing-genus
saddle estimate is used for a fixed genus, including the torus. -/
theorem nested_fixed_genus_power (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g r a d : ℕ) (hd : d < r) (ha : r+d ≤ a) :
    Tendsto (fun n : ℕ => ((n : ℝ)^a*volumeModel P g (n-a+d)/
      volumeModel P g n)/(n : ℝ)^r) atTop (𝓝 0) := by
  have hp := planar_nonstar_power_ratio_tendsto r d hd id tendsto_id
  have ht := (power_cusp_removal P G g (a-d)).mul hp
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (max a 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpow : (n : ℝ)^a=(n : ℝ)^(a-d)*(n : ℝ)^d := by
    rw [←pow_add]
    congr 1
    omega
  dsimp only [id]
  rw [show n-a+d=n-(a-d) by omega,hpow]
  ring

/-- The complete finite nested-pattern numerical majorant is o(n^r) at
EVERY fixed genus. All original cusp budgets remain in the finite sum. -/
theorem nested_numerical_fixed_genus_zero (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g r K : ℕ) (L : ℝ) :
    Tendsto (fun n : ℕ => generalPlanarRemainderNumericalBound P g n r K L /
      (n : ℝ)^r) atTop (𝓝 0) := by
  have heach : ∀a∈Finset.range (K+1),∀d∈Finset.range r,
      Tendsto (fun n : ℕ => (if r+d≤a then
        (n : ℝ)^a*volumeModel P g (n-a+d)/volumeModel P g n*(L^2/2)^r
        else 0)/(n : ℝ)^r) atTop (𝓝 0) := by
    intro a _ d hd
    by_cases ha : r+d≤a
    · have ht := (nested_fixed_genus_power P G g r a d (Finset.mem_range.mp hd) ha).mul_const
        ((L^2/2)^r)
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
  intro n
  simp only [generalPlanarRemainderNumericalBound,Finset.sum_div,mul_div_assoc]

end WP.V5.PositiveFixedSimple
