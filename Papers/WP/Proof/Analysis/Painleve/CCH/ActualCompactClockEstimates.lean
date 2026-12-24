import Papers.WP.Proof.Analysis.Painleve.CCH.FiniteActualClockBootstrap

/-! Real slow-model consistency and actual angular readiness for the finite bootstrap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveClockBootstrap
open Complex Set Filter Metric MeasureTheory
open PainleveAngularReturn PainleveMiddleClockPhase PainleveRealClockPhase PainleveGlobalSlowFlow
open PainleveClockDomain PainleveGlobalPeriods PainleveBulkAdiabatic PainleveCompactReturn
open PainlevePositivePrefix PainleveNativeElliptic PainleveNativeActual
open scoped _root_.Topology

lemma slow_model_euler_remainder {T B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (W : ℝ → PrefixState)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt W (slowField (W t)) (Icc (0 : ℝ) T) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ‖slowField (W t)‖ ≤ B)
    (hl : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      ‖slowField (W u) - slowField (W t)‖ ≤ D * ‖W u - W t‖)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb' : b ∈ Icc (0 : ℝ) T) (hab : a ≤ b) :
    ‖W b - W a - (b - a) • slowField (W a)‖ ≤ D * B * (b - a) ^ 2 := by
  have hSub : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha.1 hb'.2
  have hWLip (t : ℝ) (ht : t ∈ Icc a b) : ‖W t - W a‖ ≤ B * (b - a) := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb (convex_Icc 0 T) ha (hSub ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - a ≤ b - a) hB)
  let G := fun t : ℝ => W t - (t - a) • slowField (W a)
  have hGd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt G (slowField (W t) - slowField (W a)) (Icc a b) t := by
    have hlin := ((hasDerivWithinAt_id t (Icc a b)).sub_const a).smul_const (slowField (W a))
    dsimp only [G]
    convert ((hd t (hSub ht)).mono hSub).sub hlin using 1 <;> simp only [one_smul, id_eq]
    rfl
  have hGb (t : ℝ) (ht : t ∈ Icc a b) :
      ‖slowField (W t) - slowField (W a)‖ ≤ D * B * (b - a) := by
    exact (hl a ha t (hSub ht)).trans (by nlinarith [hWLip t ht])
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hGd hGb (convex_Icc a b)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  simpa only [G, sub_self, zero_smul, sub_zero, sub_sub, mul_assoc, pow_two, add_comm] using hh

lemma slow_model_grid_defect {T B D ρ : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (W : ℝ → PrefixState)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt W (slowField (W t)) (Icc (0 : ℝ) T) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ‖slowField (W t)‖ ≤ B)
    (hl : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      ‖slowField (W u) - slowField (W t)‖ ≤ D * ‖W u - W t‖)
    {m k : ℕ} (hm : (m : ℝ) ≤ T * ρ) (hk : k < m) :
    ‖W ((k + 1 : ℕ) / ρ) - W ((k : ℝ) / ρ) -
      (1 / ρ : ℝ) • slowField (W ((k : ℝ) / ρ))‖ ≤ D * B / ρ ^ 2 := by
  have hk0 : (k : ℝ) / ρ ∈ Icc (0 : ℝ) T :=
    ⟨div_nonneg (Nat.cast_nonneg _) hρ.le,
      (div_le_iff₀ hρ).mpr ((Nat.cast_le.mpr hk.le).trans hm)⟩
  have hk1 : ((k + 1 : ℕ) : ℝ) / ρ ∈ Icc (0 : ℝ) T :=
    ⟨div_nonneg (Nat.cast_nonneg _) hρ.le,
      (div_le_iff₀ hρ).mpr ((Nat.cast_le.mpr (by omega : k + 1 ≤ m)).trans hm)⟩
  have hdiff : ((k + 1 : ℕ) : ℝ) / ρ - (k : ℝ) / ρ = 1 / ρ := by push_cast; ring
  have hh := slow_model_euler_remainder hB hD W hd hb hl hk0 hk1
    ((div_le_div_iff_of_pos_right hρ).mpr (by exact_mod_cast (Nat.le_succ k)))
  rw [hdiff] at hh
  convert hh using 1
  ring

lemma state_neighborhood_geometry {ρ r β M : ℝ} (hρ : 0 < ρ) (hr : r ≤ 1 / 2)
    (hrβ : r ≤ β / 2) {u : ℂ} {w : PrefixState}
    (hw : 1 ≤ ‖w 1‖) (hM : ‖w 1‖ ≤ M) (hβ : (w 1).im ≤ -β)
    (hNear : ‖compactScaledState ρ u - w‖ ≤ r) :
    ρ / 2 ≤ ‖u‖ ∧ ‖u‖ / ρ ≤ M + 1 ∧ u.im / ρ ≤ -β / 2 := by
  have hn := (norm_le_pi_norm (compactScaledState ρ u - w) 1).trans hNear
  change ‖u / (ρ : ℂ) - w 1‖ ≤ r at hn
  have hLo := norm_le_norm_add_norm_sub (u / (ρ : ℂ)) (w 1)
  rw [norm_sub_rev] at hLo
  have hHi := norm_le_norm_add_norm_sub (w 1) (u / (ρ : ℂ))
  have hIm := (abs_le.mp ((abs_im_le_norm (u / (ρ : ℂ) - w 1)).trans hn)).2
  rw [sub_im, div_ofReal_im] at hIm
  have hDist : ‖w 1 - u / (ρ : ℂ)‖ ≤ r := by rwa [norm_sub_rev]
  have hNorm : ‖u / (ρ : ℂ)‖ = ‖u‖ / ρ := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  rw [hNorm] at hLo hHi
  refine ⟨?_, by linarith [hDist], by linarith⟩
  have hh : 1 / 2 ≤ ‖u‖ / ρ := by linarith [hDist]
  have hh' := (le_div_iff₀ hρ).mp hh
  nlinarith

end WP.Analysis.PainleveClockBootstrap
