import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Definitions
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCoefficientBase

/-! The exponentially tilted planar weights in (Q.4). Summability at the
critical point suffices once the physical length tilt consumes only a fixed
fraction of the deficit. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointWaists

open Set Filter WP.RandomGeometry WP.V5.DenseGeometry
open scoped Topology BigOperators

/-- The source tail sums over all cusp types strictly above the real cutoff. -/
def qLongWaistTail (P : PsiTheory) (x K u : ℝ) : ℝ :=
  ∑' k : ℕ, if K < (k : ℝ) then qLongWaistWeight P x u k else 0

lemma qLongWaistWeight_nonneg (P : PsiTheory) {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) :
    0 ≤ qLongWaistWeight P x u k := by
  unfold qLongWaistWeight
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (general_planar_type_weight_nonneg P k x hx))
    (Real.exp_pos _).le

private lemma weight_le_critical_tilt (P : PsiTheory) {x : ℝ} (hx : 0 ≤ x) (k : ℕ)
    (hk : 2 ≤ k) :
    generalPlanarTypeWeight P k x ≤ generalPlanarTypeWeight P k xCritical *
      Real.exp (-(1 - x / xCritical) * ((k - 2 : ℕ) : ℝ)) := by
  have hxc := Analysis.xCritical_pos_parameter
  have h : x ≤ xCritical * Real.exp (-(1 - x / xCritical)) := by
    have hsub := Real.one_sub_le_exp_neg (1 - x / xCritical)
    rw [sub_sub_cancel] at hsub
    simpa [mul_comm] using (div_le_iff₀ hxc).mp hsub
  simp only [generalPlanarTypeWeight, ite_eq_left hk]
  have hpow := pow_le_pow_left₀ hx h (k - 2)
  have hcoef : 0 ≤ 2 * primitivePlanarWeight P k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    exact mul_nonneg (by norm_num) (primitive_planar_weight_nonneg P j)
  calc
    _ ≤ 2 * primitivePlanarWeight P k * (xCritical * Real.exp (-(1 - x / xCritical))) ^ (k - 2) :=
      mul_le_mul_of_nonneg_left hpow hcoef
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; ring

/-- A pointwise summable majorant on cusp types beyond the real cutoff. -/
lemma qLongWaistWeight_le (P : PsiTheory) {x K u : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hsmall : 2 * Real.pi * u ≤ (1 - x / xCritical) / 4)
    {k : ℕ} (hK : K < (k : ℝ)) :
    qLongWaistWeight P x u k ≤
      (32 / (1 - x / xCritical) ^ 2 * Real.exp (3 / 2 - (1 - x / xCritical) * K / 2)) *
        generalPlanarTypeWeight P k xCritical := by
  let e := 1 - x / xCritical
  have he : 0 < e := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have he1 : e ≤ 1 := sub_le_self _ (div_nonneg hx.1.le Analysis.xCritical_pos_parameter.le)
  have hw := general_planar_type_weight_nonneg P k xCritical Analysis.xCritical_pos_parameter.le
  by_cases hk : 2 ≤ k
  · have hy : 0 ≤ (k : ℝ) - 1 := by
      have h : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    have hc : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk]; norm_num
    have hrad : qLongWaistRadius u k ≤ e * ((k : ℝ) - 1) / 4 := by
      unfold qLongWaistRadius
      calc
        _ ≤ e / 4 * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_right hsmall hy
        _ = _ := by ring
    have hpoly : ((k : ℝ) - 1) ^ 2 ≤ 32 / e ^ 2 * Real.exp (e * ((k : ℝ) - 1) / 4) := by
      have h := Real.pow_div_factorial_le_exp (e * ((k : ℝ) - 1) / 4) (by positivity) 2
      norm_num at h
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
      nlinarith only [h]
    have heK := mul_le_mul_of_nonneg_left hK.le he.le
    have hexp : e * ((k : ℝ) - 1) / 4 + (-e * ((k - 2 : ℕ) : ℝ) +
        qLongWaistRadius u k) ≤ 3 / 2 - e * K / 2 := by
      rw [hc]
      linarith
    change _ ≤ (32 / e ^ 2 * Real.exp (3 / 2 - e * K / 2)) * _
    calc
      _ ≤ ((k : ℝ) - 1) ^ 2 * (generalPlanarTypeWeight P k xCritical *
           Real.exp (-e * ((k - 2 : ℕ) : ℝ))) * Real.exp (qLongWaistRadius u k) := by
        unfold qLongWaistWeight
        gcongr
        exact weight_le_critical_tilt P hx.1.le k hk
      _ = (((k : ℝ) - 1) ^ 2 * Real.exp (-e * ((k - 2 : ℕ) : ℝ) + qLongWaistRadius u k)) *
           generalPlanarTypeWeight P k xCritical := by rw [Real.exp_add]; ring
      _ ≤ ((32 / e ^ 2 * Real.exp (e * ((k : ℝ) - 1) / 4)) *
           Real.exp (-e * ((k - 2 : ℕ) : ℝ) + qLongWaistRadius u k)) *
           generalPlanarTypeWeight P k xCritical := by gcongr
      _ = (32 / e ^ 2 * Real.exp (e * ((k : ℝ) - 1) / 4 +
             (-e * ((k - 2 : ℕ) : ℝ) + qLongWaistRadius u k))) *
           generalPlanarTypeWeight P k xCritical := by
        rw [Real.exp_add (e * ((k : ℝ) - 1) / 4) (-e * ((k - 2 : ℕ) : ℝ) + qLongWaistRadius u k)]
        ring
      _ ≤ _ := by gcongr
  · simp [qLongWaistWeight, generalPlanarTypeWeight, hk]

lemma qLongWaistTail_summable (P : PsiTheory) {x K u : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hsmall : 2 * Real.pi * u ≤ (1 - x / xCritical) / 4) :
    Summable (fun k : ℕ => if K < (k : ℝ) then qLongWaistWeight P x u k else 0) := by
  apply Summable.of_nonneg_of_le _ _
    ((general_planar_type_weight_summable P xCritical
      ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩).mul_left
      (32 / (1 - x / xCritical) ^ 2 * Real.exp (3 / 2 - (1 - x / xCritical) * K / 2)))
  · intro k
    split_ifs
    · exact qLongWaistWeight_nonneg P hx.1.le u k
    · exact le_rfl
  · intro k
    split_ifs with hk
    · exact qLongWaistWeight_le P hx hsmall hk
    · exact mul_nonneg (by positivity)
        (general_planar_type_weight_nonneg P k xCritical Analysis.xCritical_pos_parameter.le)

lemma qLongWaistTail_le (P : PsiTheory) {x K u : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hsmall : 2 * Real.pi * u ≤ (1 - x / xCritical) / 4) :
    qLongWaistTail P x K u ≤
      (32 / (1 - x / xCritical) ^ 2 * Real.exp (3 / 2 - (1 - x / xCritical) * K / 2)) *
        generalPlanarTotalWeight P xCritical := by
  unfold qLongWaistTail generalPlanarTotalWeight
  rw [← tsum_mul_left]
  apply (qLongWaistTail_summable P hx hsmall).tsum_le_tsum _
    ((general_planar_type_weight_summable P xCritical
      ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩).mul_left _)
  intro k
  split_ifs with hk
  · exact qLongWaistWeight_le P hx hsmall hk
  · exact mul_nonneg (by positivity)
      (general_planar_type_weight_nonneg P k xCritical Analysis.xCritical_pos_parameter.le)

lemma qLongWaistTypes_sum_le_tail (P : PsiTheory) {x K u : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hsmall : 2 * Real.pi * u ≤ (1 - x / xCritical) / 4) (n : ℕ) :
    (∑ k ∈ qLongWaistTypes n K, qLongWaistWeight P x u k) ≤ qLongWaistTail P x K u := by
  unfold qLongWaistTail
  trans ∑ k ∈ qLongWaistTypes n K, if K < (k : ℝ) then qLongWaistWeight P x u k else 0
  · apply Finset.sum_le_sum
    intro k hk
    rw [ite_eq_left (Finset.mem_filter.mp hk).2]
  · apply (qLongWaistTail_summable P hx hsmall).sum_le_tsum
    intro k _
    split_ifs
    · exact qLongWaistWeight_nonneg P hx.1.le u k
    · exact le_rfl

/-- The exact source ratio threshold eventually consumes at most a quarter of
the saddle deficit in the length exponential. -/
theorem qWaistRatio_eventually_small (gs ns : ℕ → ℕ)
    (hgInf : Tendsto gs atTop atTop) (hnat : Tendsto ns atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) :
    ∀ᶠ g in atTop,
      0 ≤ qWaistRatio (gs g) (ns g) C₁ c ∧
      2 * Real.pi * qWaistRatio (gs g) (ns g) C₁ c ≤ denseEpsilon (gs g) (ns g) / 4 := by
  have hn : Tendsto (fun g : ℕ => (ns g : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hnat)
  have hlog := Real.tendsto_log_atTop.comp hn
  filter_upwards [hgInf.eventually_ge_atTop (1 : ℕ), hnat.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (max 1 (8 * Real.pi * c))] with g hg hng hL
  let L := Real.log ((ns g : ℝ) + 2)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 8 * Real.pi * c ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C₁ := by linarith
  have hx := general_planar_saddle_mem (gs g) (ns g) hg hng
  have he : 0 < denseEpsilon (gs g) (ns g) :=
    sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hu : qWaistRatio (gs g) (ns g) C₁ c = c * denseEpsilon (gs g) (ns g) / (C₁ * L ^ 2) := by
    unfold qWaistRatio qWaistCutoff
    change c * L⁻¹ / (C₁ * L / denseEpsilon (gs g) (ns g)) = _
    field_simp [hLpos.ne', hCpos.ne', he.ne']
  refine ⟨by rw [hu]; positivity, ?_⟩
  rw [hu, ← mul_div_assoc]
  apply (div_le_iff₀ (show 0 < C₁ * L ^ 2 by positivity)).mpr
  have hden : 8 * Real.pi * c ≤ C₁ * L ^ 2 := by
    calc
      _ ≤ L := hL2
      _ ≤ L ^ 2 := by nlinarith
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hden (div_nonneg he.le (by norm_num : (0 : ℝ) ≤ 4))
  nlinarith only [hmul]

private lemma cutoff_tail_bound (P : PsiTheory) {g n : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) {C₁ c : ℝ} (hC₁ : 8 ≤ C₁)
    (hu : 0 ≤ qWaistRatio g n C₁ c)
    (hsmall : 2 * Real.pi * qWaistRatio g n C₁ c ≤ denseEpsilon g n / 4) :
    (n : ℝ) * (qWaistRatio g n C₁ c)^2 *
      qLongWaistTail P (primitiveSaddleX g n) (qWaistCutoff g n C₁) (qWaistRatio g n C₁ c) ≤
      (32 * Real.exp (3 / 2) * generalPlanarTotalWeight P xCritical) / ((n : ℝ) + 2) := by
  let e := denseEpsilon g n
  let L := Real.log ((n : ℝ) + 2)
  let u := qWaistRatio g n C₁ c
  let K := qWaistCutoff g n C₁
  let W := generalPlanarTotalWeight P xCritical
  change (n : ℝ) * u ^ 2 * qLongWaistTail P (primitiveSaddleX g n) K u ≤
    (32 * Real.exp (3 / 2) * W) / ((n : ℝ) + 2)
  have hw : 0 ≤ W := general_planar_total_weight_nonneg P _ Analysis.xCritical_pos_parameter.le
  have hx := general_planar_saddle_mem g n hg hn
  have he : 0 < e := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hu' : u ≤ e := by
    have hpi := Real.pi_gt_three
    have h1 := mul_nonneg hu (show 0 ≤ 2 * Real.pi - 1 by linarith)
    linarith
  have hratio : u ^ 2 / e ^ 2 ≤ 1 := by
    exact (div_le_one (sq_pos_of_pos he)).mpr (pow_le_pow_left₀ hu hu' 2)
  have hKL : e * K = C₁ * L := by
    change e * (C₁ * L / e) = _
    field_simp
  have hpow : Real.exp (2 * L) = ((n : ℝ) + 2) ^ 2 := by
    rw [two_mul, Real.exp_add]
    unfold L
    rw [Real.exp_log (by positivity)]
    ring
  have hE : Real.exp (3 / 2 - e * K / 2) ≤ Real.exp (3 / 2) / ((n : ℝ) + 2) ^ 2 := by
    calc
      _ ≤ Real.exp (3 / 2 - 2 * L) := by
        apply Real.exp_le_exp.mpr
        rw [hKL]
        nlinarith [mul_nonneg (show 0 ≤ C₁ - 4 by linarith) hL]
      _ = _ := by rw [Real.exp_sub, hpow]
  have hn' : (n : ℝ) / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  calc
    _ ≤ (n : ℝ) * u ^ 2 * ((32 / e ^ 2 * Real.exp (3 / 2 - e * K / 2)) * W) :=
      mul_le_mul_of_nonneg_left (qLongWaistTail_le P hx hsmall) (by positivity)
    _ = (u ^ 2 / e ^ 2) * (32 * (n : ℝ) * Real.exp (3 / 2 - e * K / 2) * W) := by ring
    _ ≤ 1 * (32 * (n : ℝ) * Real.exp (3 / 2 - e * K / 2) * W) := by gcongr
    _ ≤ 1 * (32 * (n : ℝ) * (Real.exp (3 / 2) / ((n : ℝ) + 2) ^ 2) * W) := by gcongr
    _ = (32 * Real.exp (3 / 2) * W) * ((n : ℝ) / ((n : ℝ) + 2) ^ 2) := by ring
    _ ≤ (32 * Real.exp (3 / 2) * W) * (1 / ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    _ = _ := by ring

/-- The full source tail in (Q.4), including its prefactor, tends to zero
at the precise (Q.2) cutoffs. -/
theorem qLongWaistInfiniteTail_tendsto_zero (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hgInf : Tendsto gs atTop atTop) (hnat : Tendsto ns atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) :
    Tendsto (fun g : ℕ => (ns g : ℝ) * (qWaistRatio (gs g) (ns g) C₁ c)^2 *
      qLongWaistTail P (primitiveSaddleX (gs g) (ns g)) (qWaistCutoff (gs g) (ns g) C₁)
        (qWaistRatio (gs g) (ns g) C₁ c)) atTop (𝓝 0) := by
  have hn : Tendsto (fun g : ℕ => (ns g : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hnat)
  have hmajor := hn.const_div_atTop (32 * Real.exp (3 / 2) * generalPlanarTotalWeight P xCritical)
  refine squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [hgInf.eventually_ge_atTop (1 : ℕ), hnat.eventually_ge_atTop 2] with g hg hng
    have hx := general_planar_saddle_mem (gs g) (ns g) hg hng
    apply mul_nonneg (by positivity)
    unfold qLongWaistTail
    apply tsum_nonneg
    intro k
    split_ifs
    · exact qLongWaistWeight_nonneg P hx.1.le _ k
    · exact le_rfl
  · filter_upwards [hgInf.eventually_ge_atTop (1 : ℕ), hnat.eventually_ge_atTop 2,
      qWaistRatio_eventually_small gs ns hgInf hnat C₁ c hC₁ hc] with g hg hng h
    exact cutoff_tail_bound P hg hng hC₁ h.1 h.2

/-- The same limit for the finite set of feasible cusp types of the surface. -/
theorem qLongWaistTail_tendsto_zero (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hgInf : Tendsto gs atTop atTop) (hnat : Tendsto ns atTop atTop)
    (C₁ c : ℝ) (hC₁ : 8 ≤ C₁) (hc : 0 < c) :
    Tendsto (fun g : ℕ => (ns g : ℝ) * (qWaistRatio (gs g) (ns g) C₁ c)^2 *
      ∑ k ∈ qLongWaistTypes (ns g) (qWaistCutoff (gs g) (ns g) C₁),
        qLongWaistWeight P (primitiveSaddleX (gs g) (ns g)) (qWaistRatio (gs g) (ns g) C₁ c) k)
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (qLongWaistInfiniteTail_tendsto_zero P gs ns hgInf hnat C₁ c hC₁ hc)
  · filter_upwards [hgInf.eventually_ge_atTop (1 : ℕ), hnat.eventually_ge_atTop 2] with g hg hng
    have hx := general_planar_saddle_mem (gs g) (ns g) hg hng
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun k _ => qLongWaistWeight_nonneg P hx.1.le _ k))
  · filter_upwards [hgInf.eventually_ge_atTop (1 : ℕ), hnat.eventually_ge_atTop 2,
      qWaistRatio_eventually_small gs ns hgInf hnat C₁ c hC₁ hc] with g hg hng h
    exact mul_le_mul_of_nonneg_left (qLongWaistTypes_sum_le_tail P
      (general_planar_saddle_mem (gs g) (ns g) hg hng) h.2 _) (by positivity)

end WP.V5.EndpointWaists
