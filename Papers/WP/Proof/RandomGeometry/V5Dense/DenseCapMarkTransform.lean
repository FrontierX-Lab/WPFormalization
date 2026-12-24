import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentAsymptotic
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualMomentRadiusComparison

/-! The growing-cap mark law in Appendix P.1, evaluated at the original integer saddle. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory ProbabilityTheory
open WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseM2
open scoped Topology

/-- The paper's normalized mark weights, with (k=j+2) so both stable and
unbounded cusp sizes are represented by `j : ℕ`. -/
def denseCapMarkWeight (P : PsiTheory) (x : ℝ) (j : ℕ) : ℝ :=
  (((j : ℝ) + 1) ^ 2 * generalPlanarTypeWeight P (j + 2) x) / areaMoment P 2 x

theorem denseCapMarkWeight_nonneg (P : PsiTheory) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) xCritical)
    (j : ℕ) : 0 ≤ denseCapMarkWeight P x j :=
  div_nonneg (mul_nonneg (sq_nonneg _) (general_planar_type_weight_nonneg P _ _ hx.1))
    ((areaMoment_two_ge_one P x hx).trans' zero_le_one)

theorem denseCapMarkWeight_hasSum_one (P : PsiTheory) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) xCritical) :
    HasSum (denseCapMarkWeight P x) 1 := by
  have hm : 0 < areaMoment P 2 x := zero_lt_one.trans_le (areaMoment_two_ge_one P x hx)
  have hs := (momentTwo_summable P x hx).hasSum.div_const (areaMoment P 2 x)
  rw [← areaMoment_two_eq, div_self hm.ne'] at hs
  exact hs

/-- Exact P.1 tilt of the probability-weighted mark series. -/
theorem denseCapMark_transform_eq (P : PsiTheory) {x : ℝ} (_hx : x ∈ Ico (0 : ℝ) xCritical)
    (u : ℝ) (hy : x * Real.exp (-u * (1 - x / xCritical)) ∈ Ico (0 : ℝ) xCritical) :
    HasSum (fun j : ℕ => denseCapMarkWeight P x j * Real.exp (-u * ((1 - x / xCritical) *
      ((j : ℝ) + 1))))
      (Real.exp (-u * (1 - x / xCritical)) *
        (areaMoment P 2 (x * Real.exp (-u * (1 - x / xCritical))) / areaMoment P 2 x)) := by
  let z := Real.exp (-u * (1 - x / xCritical))
  have hs := ((momentTwo_summable P (x * z) hy).hasSum.div_const (areaMoment P 2 x)).mul_left z
  rw [← areaMoment_two_eq] at hs
  convert hs using 1
  funext j
  have hw : generalPlanarTypeWeight P (j + 2) (x * z) =
      generalPlanarTypeWeight P (j + 2) x * z ^ j := by
    rw [general_planar_type_weight_add_two, general_planar_type_weight_add_two, mul_pow]
    ring
  have he : Real.exp (-u * ((1 - x / xCritical) * ((j : ℝ) + 1))) = z ^ j * z := by
    dsimp [z]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [denseCapMarkWeight, hw, he]
  ring

private theorem tilt_deficit_tendsto (u : ℝ) :
    Tendsto (fun e : ℝ => (1 - (1 - e) * Real.exp (-u * e)) / e) (𝓝[>] 0)
      (𝓝 (1 + u)) := by
  have ha : HasDerivAt (fun e : ℝ => 1 - e) (-1) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).const_sub 1 using 1 <;> simp
  have hb : HasDerivAt (fun e : ℝ => Real.exp (-u * e)) (-u) 0 := by
    simpa only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-u)).exp
  have hc : HasDerivAt (fun e : ℝ => 1 - (1 - e) * Real.exp (-u * e)) (1 + u) 0 := by
    convert (ha.mul hb).const_sub 1 using 1
    simp [add_comm]
  simpa only [zero_add, mul_zero, Real.exp_zero, sub_zero, one_mul, sub_self,
    smul_eq_mul, div_eq_mul_inv, mul_comm] using hc.tendsto_slope_zero_right

/-- Shifting (x) by the mark transform changes the leading critical
deficit by (1+u). This includes the positive exponential tilt (u=-d)
used for the large-mark tail when (0<d<1). -/
theorem denseCapMark_shifted_moment_ratio (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (u : ℝ) (hu : -1 < u) :
    let x := fun g => primitiveSaddleX g (n g)
    let e := fun g => denseEpsilon g (n g)
    let y := fun g => x g * Real.exp (-u * e g)
    (∀ᶠ g in atTop, y g ∈ Ioo (0 : ℝ) xCritical) ∧
    Tendsto (fun g => Real.exp (-u * e g) * (areaMoment P 2 (y g) / areaMoment P 2 (x g)))
      atTop (𝓝 ((Real.sqrt (1 + u))⁻¹)) := by
  intro x e y
  have hxc := Analysis.xCritical_pos_parameter
  have hX := dense_saddle_tendsto_left n hn
  have hx : Tendsto x atTop (𝓝 xCritical) := hX.mono_right nhdsWithin_le_nhds
  have he : Tendsto e atTop (𝓝 (0 : ℝ)) := by
    simpa only [e, denseEpsilon, div_self hxc.ne', sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub (hx.div_const xCritical)
  have hpos : ∀ᶠ g in atTop, x g ∈ Ioo (0 : ℝ) xCritical ∧ 0 < e g := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have h := dense_parameters_positive P g (n g) hg hng
    exact ⟨h.1, h.2.1⟩
  have he' : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he, hpos.mono (fun _ hg => hg.2)⟩
  let ey := fun g => 1 - y g / xCritical
  have hequiv (g : ℕ) : ey g = 1 - (1 - e g) * Real.exp (-u * e g) := by
    dsimp only [ey, y, e, denseEpsilon, x]
    rw [sub_sub_cancel]
    ring
  have hD : Tendsto (fun g => ey g / e g) atTop (𝓝 (1 + u)) := by
    simpa only [Function.comp_def, hequiv] using (tilt_deficit_tendsto u).comp he'
  have h1u : 0 < 1 + u := by linarith
  have hY : ∀ᶠ g in atTop, y g ∈ Ioo (0 : ℝ) xCritical ∧ 0 < ey g := by
    filter_upwards [hpos, hD.eventually_const_lt h1u] with g hg hd
    have hey : 0 < ey g := (div_pos_iff.mp hd).resolve_right (fun h => h.2.not_gt hg.2) |>.1
    refine ⟨⟨mul_pos hg.1.1 (Real.exp_pos _), ?_⟩, hey⟩
    exact (div_lt_one hxc).mp (sub_pos.mp hey)
  refine ⟨hY.mono (fun _ hg => hg.1), ?_⟩
  have hexp : Tendsto (fun g => Real.exp (-u * e g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul (-u))
  have hy : Tendsto y atTop (𝓝[<] xCritical) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hY.mono (fun _ hg => hg.1.2)⟩
    simpa only [y, mul_one] using hx.mul hexp
  let C := Real.sqrt (2 / (criticalB * xCritical))
  have hC : C ≠ 0 := (Real.sqrt_pos.mpr (div_pos (by norm_num)
    (mul_pos criticalB_pos hxc))).ne'
  have hMy : Tendsto (fun g => Real.sqrt (ey g) * areaMoment P 2 (y g)) atTop (𝓝 C) :=
    (momentTwo_critical_leading P).comp hy
  have hMx : Tendsto (fun g => Real.sqrt (e g) * areaMoment P 2 (x g)) atTop (𝓝 C) :=
    dense_momentTwo_critical_leading P n hn
  have hlim := hexp.mul ((hMy.div hMx hC).div hD.sqrt (Real.sqrt_pos.mpr h1u).ne')
  rw [div_self hC, one_mul, one_div] at hlim
  apply hlim.congr'
  filter_upwards [hpos, hY] with g hxg hyg
  have hM' : 0 < areaMoment P 2 (x g) := zero_lt_one.trans_le
    (areaMoment_two_ge_one P (x g) ⟨hxg.1.1.le, hxg.1.2⟩)
  simp only [Pi.div_apply]
  rw [Real.sqrt_div hyg.2.le]
  field_simp [(Real.sqrt_pos.mpr hxg.2).ne', (Real.sqrt_pos.mpr hyg.2).ne', hM'.ne']

/-- The literal exponential transform of the original area-biased mark
weights has the Gamma(1/2,1) transform limit for every (u>-1). -/
theorem denseCapMark_transform_tendsto (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (u : ℝ) (hu : -1 < u) :
    Tendsto (fun g => ∑' j : ℕ, denseCapMarkWeight P (primitiveSaddleX g (n g)) j *
      Real.exp (-u * (denseEpsilon g (n g) * ((j : ℝ) + 1)))) atTop
        (𝓝 ((Real.sqrt (1 + u))⁻¹)) := by
  obtain ⟨hy, hlim⟩ := denseCapMark_shifted_moment_ratio P n hn u hu
  apply hlim.congr'
  filter_upwards [hy, eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hy hg hng
  have hx := (dense_parameters_positive P g (n g) hg hng).1
  exact (denseCapMark_transform_eq P ⟨hx.1.le, hx.2⟩ u ⟨hy.1.le, hy.2⟩).tsum_eq.symm

end WP.V5.DenseCapCount
