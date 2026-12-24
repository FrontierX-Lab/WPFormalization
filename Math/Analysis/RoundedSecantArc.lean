import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Smooth approximation of a real-parameter curve by rounded secants, with relative time margins. -/

noncomputable section
set_option autoImplicit false
open Set
namespace WP.Spectral.RelativeGeodesic

theorem exists_cell_of_finite_parameter_partition
    (t : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Icc (t 0) (t n)) :
    ∃ i < n, x ∈ Icc (t i) (t (i + 1)) := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ n =>
    induction n with
    | zero => exact ⟨0, zero_lt_one, hx⟩
    | succ n ih =>
      by_cases h : x ≤ t (n + 1)
      · obtain ⟨i, hi, hI⟩ := ih (by omega) ⟨hx.1, h⟩
        exact ⟨i, hi.trans (Nat.lt_succ_self _), hI⟩
      · exact ⟨n + 1, Nat.lt_succ_self _, ⟨le_of_not_ge h, hx.2⟩⟩

end WP.Spectral.RelativeGeodesic

end

/-! Uniform comparison of secant velocity with the old derivative on a
slightly larger time interval, including across a rounded vertex. -/

noncomputable section
set_option autoImplicit false

open Metric Set

namespace WP.Spectral.RelativeGeodesic

/-- Adjacent short secants can both be compared to the original velocity
at a common nearby time. -/
theorem exists_uniform_secant_velocity_near
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) (hq : ContDiff ℝ 1 q) {a b ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ s ∈ Icc a b,
      u < v → |u - s| < δ → |v - s| < δ →
      ‖(v - u)⁻¹ • (q v - q u) - deriv q s‖ ≤ ε := by
  obtain ⟨δ, hδ, hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      hq.continuous_deriv_one.continuousOn) ε hε
  refine ⟨δ, hδ, fun u hu v hv s hs huv hus hvs => ?_⟩
  let d₀ := deriv q s
  let w := v - u
  have hw : 0 < w := sub_pos.mpr huv
  have hNear (t : ℝ) (ht : t ∈ Icc u v) : ‖deriv q t - d₀‖ ≤ ε := by
    have hSub : t ∈ Icc a b := ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    have hDist : dist t s < δ := by
      rw [Real.dist_eq, abs_lt] at *
      exact ⟨hus.1.trans_le (sub_le_sub_right ht.1 _),
        (sub_le_sub_right ht.2 _).trans_lt hvs.2⟩
    exact le_of_lt (by simpa only [dist_eq_norm] using hUniform t hSub s hs hDist)
  let R (t : ℝ) := q t - (t - u) • d₀
  have hR (t : ℝ) : HasDerivAt R (deriv q t - d₀) t :=
    (hq.differentiable one_ne_zero t).hasDerivAt.sub (by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id t).sub_const u).smul_const d₀))
  have hBound := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hR t).hasDerivWithinAt)
    (fun t ht => hNear t (Ico_subset_Icc_self ht)) v ⟨huv.le, le_rfl⟩
  have hDifference : R v - R u = q v - q u - w • d₀ := by
    dsimp only [R, w]
    rw [sub_self, zero_smul, sub_zero]
    abel
  change ‖w⁻¹ • (q v - q u) - d₀‖ ≤ ε
  have hSec : w⁻¹ • (q v - q u) - d₀ = w⁻¹ • (R v - R u) := by
    simp only [hDifference, smul_sub, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  rw [hSec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  calc
    w⁻¹ * ‖R v - R u‖ ≤ w⁻¹ * (ε * w) :=
      mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hw.le)
    _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hw.ne', mul_one]

end WP.Spectral.RelativeGeodesic

end

/-! Round a literal secant vertex with a uniform velocity estimate,
independent of the radius of its smoothing neighborhood. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

private def roundedPositiveUnit (t : ℝ) : ℝ :=
  t * Real.smoothTransition ((t + 1) / 2)

private theorem roundedPositiveUnit_smooth : ContDiff ℝ ∞ roundedPositiveUnit := by
  unfold roundedPositiveUnit
  fun_prop

private theorem roundedPositiveUnit_zero {t : ℝ} (ht : t ≤ -1) :
    roundedPositiveUnit t = 0 := by
  rw [roundedPositiveUnit, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem roundedPositiveUnit_id {t : ℝ} (ht : 1 ≤ t) :
    roundedPositiveUnit t = t := by
  rw [roundedPositiveUnit, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem exists_bound_deriv_roundedPositiveUnit :
    ∃ M > (0 : ℝ), ∀ t : ℝ, |deriv roundedPositiveUnit t| ≤ M := by
  have hD : Continuous (deriv roundedPositiveUnit) :=
    (roundedPositiveUnit_smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv_one
  obtain ⟨t₀, ht₀, hMax⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) hD.abs.continuousOn
  let M := max 1 |deriv roundedPositiveUnit t₀|
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M, zero_lt_one.trans_le hM, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · exact (hMax ht).trans (le_max_right _ _)
  have hOut : t < -2 ∨ 2 < t := by simpa only [mem_Icc, not_and_or, not_le] using ht
  rcases hOut with h | h
  · have hGerm : roundedPositiveUnit =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (h.trans (by norm_num : (-2 : ℝ) < -1))] with u hu
      exact roundedPositiveUnit_zero hu.le
    rw [hGerm.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans hM
  · have hGerm : roundedPositiveUnit =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioi.mem_nhds ((by norm_num : (1 : ℝ) < 2).trans h)] with u hu
      exact roundedPositiveUnit_id hu.le
    rw [hGerm.deriv_eq, deriv_id, abs_one]
    exact hM

/-- The exact original two affine germs at a secant vertex admit a
smooth rounding through that vertex. Its velocity differs from
the incoming velocity by a uniform multiple of the adjacent velocities’
difference. Each shared linear coordinate keeps the original time. -/
theorem exists_controlled_rounding_of_original_secant_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ M > (0 : ℝ), ∀ (p u v : E) (ε : ℝ), 0 < ε →
      ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧ F 0 = p ∧
        (∀ t ≤ -ε, F t = p + t • u) ∧ (∀ t ≥ ε, F t = p + t • v) ∧
        (∀ t, ‖deriv F t - u‖ ≤ M * ‖v - u‖) ∧
        ∀ (L : E →L[ℝ] ℝ), L u = L v → ∀ t, L (F t) = L p + t * L u := by
  obtain ⟨M, hM, hDeriv⟩ := exists_bound_deriv_roundedPositiveUnit
  refine ⟨M, hM, fun p u v ε hε => ?_⟩
  let d (t : ℝ) := ε * roundedPositiveUnit (t / ε)
  let F (t : ℝ) := p + (t • u + d t • (v - u))
  have hd : ContDiff ℝ ∞ d :=
    (show ContDiff ℝ ∞ (fun _ : ℝ => ε) from contDiff_const).mul
      (roundedPositiveUnit_smooth.comp (contDiff_id.div_const ε))
  have hF : ContDiff ℝ ∞ F :=
    contDiff_const.add ((contDiff_id.smul contDiff_const).add (hd.smul contDiff_const))
  have hD (t : ℝ) : HasDerivAt d (deriv roundedPositiveUnit (t / ε)) t := by
    have h := ((roundedPositiveUnit_smooth.differentiable (by simp) (t / ε)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const ε)).const_mul ε
    change HasDerivAt d (ε * (deriv roundedPositiveUnit (t / ε) * (1 / ε))) t at h
    convert h using 1
    field_simp
  refine ⟨F, hF, by simp [F, d, roundedPositiveUnit], ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hh : t / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
    simp only [F, d, roundedPositiveUnit_zero hh, mul_zero, zero_smul, add_zero]
  · intro t ht
    have hh : 1 ≤ t / ε := (le_div_iff₀ hε).mpr (by linarith)
    have he : d t = t := by
      dsimp only [d]
      rw [roundedPositiveUnit_id hh, mul_div_cancel₀ _ hε.ne']
    change p + (t • u + d t • (v - u)) = p + t • v
    rw [he]
    module
  · intro t
    have hDerivF : HasDerivAt F (u + deriv roundedPositiveUnit (t / ε) • (v - u)) t := by
      have hLin := (hasDerivAt_id t).smul_const u
      simpa only [F, Pi.add_apply, id_eq, one_smul] using (hLin.add ((hD t).smul_const (v - u))).const_add p
    rw [hDerivF.deriv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hDeriv _) (norm_nonneg _)
  · intro L he t
    simp only [F, map_add, map_smul, map_sub, he, sub_self, smul_eq_mul, mul_zero, add_zero]

end WP.Spectral.RelativeGeodesic

end

/-! Smooth all vertices of a finite secant family in separated time
intervals. Every intervening affine portion and the original vertex
times remain exact. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- The entire finite chain admits one smooth rounding, assembled from
the same controlled local roundings and retaining every vertex value. -/
theorem exists_uniform_smooth_rounding_of_finite_secant_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ M > (0 : ℝ), ∀ (t : ℕ → ℝ) (_ : StrictMono t) (w : ℕ → E) (n : ℕ)
      (ε : ℝ) (_ : 0 < ε) (_ : ∀ i < n, 2 * ε < t (i + 1) - t i),
    let v := fun i : ℕ => (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
    let A := fun i : ℕ => fun x : ℝ => w i + (x - t i) • v i
    ∃ g : ℝ → E,
      ContDiff ℝ ∞ g ∧
      (∀ x ≤ t 1 - ε, g x = A 0 x) ∧ (∀ x ≥ t n + ε, g x = A n x) ∧
      (∀ i < n, ∀ x ∈ Icc (t i + ε) (t (i + 1) - ε), g x = A i x) ∧
      (∀ i ≤ n, g (t i) = w i) ∧
      ∀ i < n, ∃ G : ℝ → E, ContDiff ℝ ∞ G ∧ G 0 = w (i + 1) ∧
        (∀ x ∈ Icc (t (i + 1) - ε) (t (i + 1) + ε), g x = G (x - t (i + 1))) ∧
        ∀ x : ℝ, ‖deriv G x - v i‖ ≤ M * ‖v (i + 1) - v i‖ := by
  obtain ⟨M, hM, hRound⟩ := exists_controlled_rounding_of_original_secant_vertex (E := E)
  refine ⟨M, hM, fun t ht w n ε hε hGap => ?_⟩
  let v (i : ℕ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
  let A (i : ℕ) (x : ℝ) := w i + (x - t i) • v i
  change ∃ g : ℝ → E,
    ContDiff ℝ ∞ g ∧
    (∀ x ≤ t 1 - ε, g x = A 0 x) ∧ (∀ x ≥ t n + ε, g x = A n x) ∧
    (∀ i < n, ∀ x ∈ Icc (t i + ε) (t (i + 1) - ε), g x = A i x) ∧
    (∀ i ≤ n, g (t i) = w i) ∧
    ∀ i < n, ∃ G : ℝ → E, ContDiff ℝ ∞ G ∧ G 0 = w (i + 1) ∧
      (∀ x ∈ Icc (t (i + 1) - ε) (t (i + 1) + ε), g x = G (x - t (i + 1))) ∧
      ∀ x : ℝ, ‖deriv G x - v i‖ ≤ M * ‖v (i + 1) - v i‖
  choose R hRS hR₀ hRL hRR hRD _ using fun i : ℕ =>
    hRound (w (i + 1)) (v i) (v (i + 1)) ε hε
  have hAS (i : ℕ) : ContDiff ℝ ∞ (A i) := by
    dsimp only [A]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hVertex (i : ℕ) : A i (t (i + 1)) = w (i + 1) := by
    have hNonzero := sub_ne_zero.mpr (ht (Nat.lt_succ_self i)).ne'
    dsimp only [A, v]
    rw [smul_smul, mul_inv_cancel₀ hNonzero, one_smul, add_comm, sub_add_cancel]
  have hRecenter (i : ℕ) (x : ℝ) :
      w (i + 1) + (x - t (i + 1)) • v i = A i x := by
    rw [← hVertex]
    dsimp only [A]
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  let G : ℕ → ℝ → E := Nat.rec (A 0) fun i prev x =>
    prev x + (R i (x - t (i + 1)) - A i x)
  have hGSucc (i : ℕ) (x : ℝ) :
      G (i + 1) x = G i x + (R i (x - t (i + 1)) - A i x) := rfl
  have hGS (i : ℕ) : ContDiff ℝ ∞ (G i) := by
    induction i with
    | zero => exact hAS 0
    | succ i ih =>
      exact ih.add (((hRS i).comp (contDiff_id.sub contDiff_const)).sub (hAS i))
  have hLeft (i : ℕ) (x : ℝ) (hx : x ≤ t (i + 1) - ε) : G (i + 1) x = G i x := by
    have hr : x - t (i + 1) ≤ -ε := by linarith
    rw [hGSucc, hRL i _ hr, hRecenter, sub_self, add_zero]
  have hFuture (i j : ℕ) (hij : i ≤ j) (x : ℝ) (hx : x ≤ t (i + 1) - ε) :
      G j x = G i x := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have h : x ≤ t (j + 1) - ε := hx.trans (sub_le_sub_right (ht.monotone (Nat.succ_le_succ hij)) _)
      exact (hLeft j x h).trans ih
  have hRight (i : ℕ) (x : ℝ) (hx : t i + ε ≤ x) : G i x = A i x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hOld : t i + ε ≤ x := by
        linarith [ht (Nat.lt_succ_self i)]
      have hNew : ε ≤ x - t (i + 1) := by linarith
      rw [hGSucc, ih hOld, hRR i _ hNew]
      change A i x + (A (i + 1) x - A i x) = A (i + 1) x
      abel
  have hLocal (i : ℕ) (hi : i < n) (x : ℝ)
      (hx : x ∈ Icc (t (i + 1) - ε) (t (i + 1) + ε)) :
      G n x = R i (x - t (i + 1)) := by
    have hPrev : t i + ε ≤ x := by linarith [hGap i hi, hx.1]
    have hStable : G n x = G (i + 1) x := by
      by_cases h : i + 1 = n
      · rw [h]
      · apply hFuture (i + 1) n hi x
        have hI : i + 1 < n := lt_of_le_of_ne hi h
        linarith [hGap (i + 1) hI, hx.2]
    rw [hStable, hGSucc, hRight i x hPrev]
    abel
  refine ⟨G n, hGS n, ?_, hRight n, ?_, ?_, ?_⟩
  · intro x hx
    exact hFuture 0 n (Nat.zero_le _) x hx
  · intro i hi x hx
    exact (hFuture i n hi.le x hx.2).trans (hRight i x hx.1)
  · intro i hi
    cases i with
    | zero =>
      by_cases hn : n = 0
      · subst n
        change A 0 (t 0) = w 0
        simp [A]
      have hX : t 0 ≤ t 1 - ε := by linarith [hGap 0 (Nat.pos_of_ne_zero hn)]
      rw [hFuture 0 n (Nat.zero_le _) (t 0) hX]
      change A 0 (t 0) = w 0
      simp [A]
    | succ i =>
      rw [hLocal i hi _ ⟨sub_le_self _ hε.le, le_add_of_nonneg_right hε.le⟩, sub_self, hR₀]
  · exact fun i hi => ⟨R i, hRS i, hR₀ i, hLocal i hi, hRD i⟩

end WP.Spectral.RelativeGeodesic

end

/-! Fine secants, with a separated rounding at each sampled time, are
arbitrarily close to the original curve in both value and velocity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem deriv_eq_of_eqOn_closed_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {u v x : ℝ} (huv : u < v) (hx : x ∈ Icc u v)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : EqOn f g (Icc u v)) : deriv f x = deriv g x := by
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc huv x hx)
    hf.hasDerivAt.hasDerivWithinAt (hg.hasDerivAt.hasDerivWithinAt.congr_of_mem he hx)

/-- The smooth rounded secants keep the original parameter and sample
values, and retain an exact affine portion of every secant cell.
Both the difference and its derivative can be uniformly prescribed
on the whole compact time interval. -/
theorem exists_C1_close_smooth_rounded_secants
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) (hq : ContDiff ℝ 1 q) {a b η : ℝ} (hab : a < b) (hη : 0 < η) :
    ∃ (n : ℕ) (t : ℕ → ℝ) (r : ℝ) (g : ℝ → E),
      0 < r ∧ StrictMono t ∧ t 0 = a ∧ t (n + 1) = b ∧ ContDiff ℝ ∞ g ∧
      (∀ i ≤ n + 1, g (t i) = q (t i)) ∧
      (∀ i ≤ n, ∀ x ∈ Icc (t i + r) (t (i + 1) - r),
        g x = q (t i) + (x - t i) • ((t (i + 1) - t i)⁻¹ • (q (t (i + 1)) - q (t i)))) ∧
      ∀ x ∈ Icc a b, ‖g x - q x‖ ≤ η ∧ ‖deriv g x - deriv q x‖ ≤ η := by
  obtain ⟨M, hM, hRound⟩ := exists_uniform_smooth_rounding_of_finite_secant_family (E := E)
  let L := η / (b - a + 1)
  let ε := L / (2 * M + 1)
  have hWidth : 0 < b - a := sub_pos.mpr hab
  have hM' : 0 < 2 * M + 1 := by positivity
  have hPos : 0 < b - a + 1 := by positivity
  have hL : 0 < L := div_pos hη hPos
  have hε : 0 < ε := div_pos hL hM'
  have hεL : (2 * M + 1) * ε = L := by dsimp only [ε]; field_simp
  have hεLe : ε ≤ L := by nlinarith [mul_nonneg hM.le hε.le]
  obtain ⟨δ, hδ, hNear⟩ := exists_uniform_secant_velocity_near q hq (a := a) (b := b) hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (b - a) / δ)
  have hnR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let dt := (b - a) / ((n : ℝ) + 1)
  have hdt : 0 < dt := div_pos hWidth hnR
  have hdtδ : 2 * dt < δ := by
    dsimp only [dt]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hnR).mpr
    have h := (div_lt_iff₀ hδ).mp hn
    nlinarith
  let t (i : ℕ) := a + (i : ℝ) * dt
  have hStep (i : ℕ) : t (i + 1) = t i + dt := by
    dsimp only [t]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have ht : StrictMono t := by
    intro i j hij
    have hCast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    change a + (i : ℝ) * dt < a + (j : ℝ) * dt
    linarith [mul_lt_mul_of_pos_right hCast hdt]
  have ha : t 0 = a := by simp [t]
  have hb : t (n + 1) = b := by
    dsimp only [t, dt]
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hnR.ne']
    ring
  let r := dt / 4
  have hr : 0 < r := by positivity
  have hGap (i : ℕ) : 2 * r < t (i + 1) - t i := by
    rw [hStep]
    dsimp only [r]
    linarith
  let w := q ∘ t
  obtain ⟨g, hg, hLeft, hRight, hMiddle, hSample, hCorners⟩ :=
    hRound t ht w n r hr (fun i _ => hGap i)
  let u (i : ℕ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
  let A (i : ℕ) (x : ℝ) := w i + (x - t i) • u i
  have hA (i : ℕ) (x : ℝ) : HasDerivAt (A i) (u i) x := by
    simpa only [A, id_eq, one_smul] using
      ((((hasDerivAt_id x).sub_const (t i)).smul_const (u i)).const_add (w i))
  have hVelocity (i : ℕ) (hi : i ≤ n) (x : ℝ) (hx : x ∈ Icc a b)
      (h : x ∈ Icc (t i - dt) (t (i + 1) + dt)) :
      ‖u i - deriv q x‖ ≤ ε := by
    have hI (j : ℕ) (hj : j ≤ n + 1) : t j ∈ Icc a b := by
      rw [← ha, ← hb]
      exact ⟨ht.monotone (Nat.zero_le _), ht.monotone hj⟩
    have hU : |t i - x| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [h.2, hStep i], by linarith [h.1]⟩
    have hV : |t (i + 1) - x| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [h.2], by linarith [h.1, hStep i]⟩
    exact hNear (t i) (hI i (by omega)) (t (i + 1)) (hI (i + 1) (by omega))
      x hx (ht (Nat.lt_succ_self _)) hU hV
  have hStraight (i : ℕ) (hi : i ≤ n) (x : ℝ) (hx : x ∈ Icc a b)
      (hx' : x ∈ Icc (t i - dt) (t (i + 1) + dt)) {c d : ℝ}
      (hcd : c < d) (hcdx : x ∈ Icc c d) (he : EqOn g (A i) (Icc c d)) :
      ‖deriv g x - deriv q x‖ ≤ L := by
    rw [deriv_eq_of_eqOn_closed_interval hcd hcdx (hg.differentiable (by simp) x)
      (hA i x).differentiableAt he, (hA i x).deriv]
    exact (hVelocity i hi x hx hx').trans hεLe
  have hCorner (i : ℕ) (hi : i < n) (x : ℝ) (hx : x ∈ Icc a b)
      (hx' : x ∈ Icc (t (i + 1) - r) (t (i + 1) + r)) :
      ‖deriv g x - deriv q x‖ ≤ L := by
    obtain ⟨G, hG, _, he, hVel⟩ := hCorners i hi
    have hComp (y : ℝ) : HasDerivAt (fun z => G (z - t (i + 1)))
        (deriv G (y - t (i + 1))) y := by
      have hShift : HasDerivAt (fun z : ℝ => z - t (i + 1)) 1 y := by
        exact (hasDerivAt_id y).sub_const (t (i + 1))
      simpa only [Function.comp_def, one_smul] using
        ((hG.differentiable (by simp) (y - t (i + 1))).hasDerivAt.scomp y hShift)
    have hVel₀ := hVelocity i hi.le x hx ⟨by
      linarith [hx'.1, hStep i, show r = dt / 4 from rfl],
      by linarith [hx'.2, show r = dt / 4 from rfl]⟩
    have hVel₁ := hVelocity (i + 1) hi x hx ⟨by
      linarith [hx'.1, show r = dt / 4 from rfl], by
      linarith [hx'.2, hStep (i + 1), show r = dt / 4 from rfl]⟩
    have hInner : ‖u (i + 1) - u i‖ ≤ 2 * ε := by
      rw [← sub_sub_sub_cancel_right (u (i + 1)) (u i) (deriv q x)]
      calc
        _ ≤ ‖u (i + 1) - deriv q x‖ + ‖u i - deriv q x‖ := norm_sub_le _ _
        _ ≤ 2 * ε := by linarith
    rw [deriv_eq_of_eqOn_closed_interval (by linarith : t (i + 1) - r < t (i + 1) + r)
      hx' (hg.differentiable (by simp) x) (hComp x).differentiableAt he, (hComp x).deriv]
    calc
      ‖deriv G (x - t (i + 1)) - deriv q x‖ =
          ‖(deriv G (x - t (i + 1)) - u i) + (u i - deriv q x)‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖deriv G (x - t (i + 1)) - u i‖ + ‖u i - deriv q x‖ := norm_add_le _ _
      _ ≤ M * (2 * ε) + ε :=
          add_le_add ((hVel _).trans (mul_le_mul_of_nonneg_left hInner hM.le)) hVel₀
      _ = L := by linarith
  have hDeriv (x : ℝ) (hx : x ∈ Icc a b) : ‖deriv g x - deriv q x‖ ≤ L := by
    by_cases hFirst : x ≤ t 1 - r
    · have hA0 : t 0 - r ≤ x := by linarith [hx.1, ha]
      apply hStraight 0 (Nat.zero_le _) x hx
        ⟨by linarith [hA0, show r = dt / 4 from rfl], by linarith⟩
        (show t 0 - r < t 1 - r by linarith [hStep 0]) ⟨hA0, hFirst⟩
      exact fun z hz => hLeft z hz.2
    by_cases hLast : t n + r ≤ x
    · have hB : x ≤ t (n + 1) + r := by linarith [hx.2, hb]
      apply hStraight n le_rfl x hx ⟨by linarith, by
        linarith [hB, show r = dt / 4 from rfl]⟩
        (show t n + r < t (n + 1) + r by linarith [hStep n]) ⟨hLast, hB⟩
      exact fun z hz => hRight z hz.1
    have hTime : x ∈ Icc (t 0) (t (n + 1)) := by simpa only [ha, hb] using hx
    obtain ⟨i, hi, hCell⟩ := exists_cell_of_finite_parameter_partition t (n + 1) (by omega) x hTime
    by_cases hLef : x ≤ t i + r
    · have hi₀ : 0 < i := by
        by_contra! h
        have he : i = 0 := by omega
        subst i
        linarith [hGap 0]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
      exact hCorner j (by omega) x hx ⟨by linarith [hCell.1], hLef⟩
    by_cases hRig : t (i + 1) - r ≤ x
    · have hin : i < n := by
        by_contra! h
        have he : i = n := by omega
        subst i
        linarith [hGap n]
      exact hCorner i hin x hx ⟨hRig, by linarith [hCell.2]⟩
    have hin : i < n := by
      by_contra! h
      have he : i = n := by omega
      subst i
      exact hLast (le_of_lt (lt_of_not_ge hLef))
    apply hStraight i (by omega) x hx ⟨by linarith [hCell.1], by linarith [hCell.2]⟩
      (by linarith [hGap i]) ⟨le_of_lt (lt_of_not_ge hLef), le_of_lt (lt_of_not_ge hRig)⟩
    exact hMiddle i hin
  have hLastSample : g (t (n + 1)) = w (n + 1) := by
    have hAt : t n + r ≤ t (n + 1) := by linarith [hGap n]
    have he : t (n + 1) - t n ≠ 0 := sub_ne_zero.mpr (ht (Nat.lt_succ_self n)).ne'
    change g (t (n + 1)) = _
    rw [hRight _ hAt]
    change w n + (t (n + 1) - t n) • ((t (n + 1) - t n)⁻¹ •
      (w (n + 1) - w n)) = w (n + 1)
    rw [smul_smul, mul_inv_cancel₀ he, one_smul, add_comm, sub_add_cancel]
  have hAzero : g a = q a := by simpa only [ha, w, Function.comp_apply] using hSample 0 (Nat.zero_le _)
  have hNorm (x : ℝ) (hx : x ∈ Icc a b) : ‖g x - q x‖ ≤ η := by
    let e (s : ℝ) := g s - q s
    have hD (s : ℝ) : HasDerivAt e (deriv g s - deriv q s) s :=
      (hg.differentiable (by simp) s).hasDerivAt.sub (hq.differentiable one_ne_zero s).hasDerivAt
    have H := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (hD s).hasDerivWithinAt)
      (fun s hs => hDeriv s ⟨hs.1, hs.2.le.trans hx.2⟩) x ⟨hx.1, le_rfl⟩
    have hZero : e a = 0 := sub_eq_zero.mpr hAzero
    rw [hZero, sub_zero] at H
    change ‖e x‖ ≤ η
    apply H.trans
    have hE : L * (b - a + 1) = η := (div_mul_cancel₀ _ hPos.ne')
    calc
      L * (x - a) ≤ L * (b - a + 1) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL.le
      _ = η := hE
  refine ⟨n, t, r, g, hr, ht, ha, hb, hg, ?_, ?_, fun x hx => ⟨hNorm x hx, ?_⟩⟩
  · intro i hi
    by_cases h : i = n + 1
    · exact h ▸ hLastSample
    exact hSample i (by omega)
  · intro i hi x hx
    by_cases hh : i < n
    · exact hMiddle i hh x hx
    have he : i = n := by omega
    subst i
    exact hRight x hx.1
  · apply (hDeriv x hx).trans
    exact (div_le_iff₀ hPos).mpr (by nlinarith [mul_nonneg hη.le hWidth.le])

end WP.Spectral.RelativeGeodesic

end

/-! Keep the original curve at the outer time margins while retaining
the rounded secant family on a prescribed inner interval. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- A relative rounded secant approximation agrees exactly with the
original outside the outer interval and with the rounded secants on
the full prescribed inner interval. -/
theorem exists_relative_C1_close_rounded_secants
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) (hq : ContDiff ℝ ∞ q) {a c d b η : ℝ}
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (hη : 0 < η) :
    ∃ (n : ℕ) (t : ℕ → ℝ) (r : ℝ) (g Q : ℝ → E),
      0 < r ∧ StrictMono t ∧ t 0 = a ∧ t (n + 1) = b ∧
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ Q ∧
      (∀ i ≤ n + 1, g (t i) = q (t i)) ∧
      (∀ i ≤ n, ∀ x ∈ Icc (t i + r) (t (i + 1) - r),
        g x = q (t i) + (x - t i) • ((t (i + 1) - t i)⁻¹ • (q (t (i + 1)) - q (t i)))) ∧
      EqOn Q q (Ioo a b)ᶜ ∧ EqOn Q g (Icc c d) ∧
      ∀ x ∈ Icc a b, ‖Q x - q x‖ ≤ η ∧ ‖deriv Q x - deriv q x‖ ≤ η := by
  let L (x : ℝ) := Real.smoothTransition ((x - a) / (c - a))
  let R (x : ℝ) := Real.smoothTransition ((b - x) / (b - d))
  let ψ (x : ℝ) := L x * R x
  have hL : ContDiff ℝ ∞ L := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hR : ContDiff ℝ ∞ R := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hψ : ContDiff ℝ ∞ ψ := hL.mul hR
  have hψBound (x : ℝ) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
    change L x * R x ≤ 1
    calc
      _ ≤ 1 * R x := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using (Real.smoothTransition.le_one ((b - x) / (b - d)))
  have hψOut (x : ℝ) (hx : x ∉ Ioo a b) : ψ x = 0 := by
    have h : x ≤ a ∨ b ≤ x := by simpa only [mem_Ioo, not_and_or, not_lt] using hx
    rcases h with h | h
    · have h0 : L x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hac).le)
      simp [ψ, h0]
    · have h0 : R x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hdb).le)
      simp [ψ, h0]
  have hψIn (x : ℝ) (hx : x ∈ Icc c d) : ψ x = 1 := by
    have hLone : L x = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hac)).mpr (by linarith [hx.1]))
    have hRone : R x = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hdb)).mpr (by linarith [hx.2]))
    simp [ψ, hLone, hRone]
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((hψ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one.continuousOn)
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  let ε := η / (B + 1)
  have hDen : 0 < B + 1 := by positivity
  have hε : 0 < ε := div_pos hη hDen
  obtain ⟨n, t, r, g, hr, ht, ha, hb, hg, hSample, hAffine, hClose⟩ :=
    exists_C1_close_smooth_rounded_secants q (hq.of_le (by simp))
      (hac.trans_le (hcd.trans hdb.le)) hε
  let Q (x : ℝ) := q x + ψ x • (g x - q x)
  have hQ : ContDiff ℝ ∞ Q := hq.add (hψ.smul (hg.sub hq))
  refine ⟨n, t, r, g, Q, hr, ht, ha, hb, hg, hQ, hSample, hAffine, ?_, ?_, ?_⟩
  · intro x hx
    simp [Q, hψOut x hx]
  · intro x hx
    simp [Q, hψIn x hx]
  intro x hx
  have hC₀ := (hClose x hx).1
  have hC₁ := (hClose x hx).2
  have hProd : HasDerivAt Q
      (deriv q x + (ψ x • (deriv g x - deriv q x) + deriv ψ x • (g x - q x))) x :=
    (hq.differentiable (by simp) x).hasDerivAt.add
      ((hψ.differentiable (by simp) x).hasDerivAt.smul
        ((hg.differentiable (by simp) x).hasDerivAt.sub (hq.differentiable (by simp) x).hasDerivAt))
  have hB' := (hB₀ x hx).trans (le_max_right 0 B₀)
  have hεBound : ε ≤ η := (div_le_iff₀ hDen).mpr (by nlinarith [mul_nonneg hB hη.le])
  have hErr₀ : ‖ψ x • (g x - q x)‖ ≤ ε := by
    rw [norm_smul, ← one_mul ε]
    exact mul_le_mul (hψBound x) hC₀ (norm_nonneg _) zero_le_one
  have hErr₁ : ‖ψ x • (deriv g x - deriv q x)‖ ≤ ε := by
    rw [norm_smul, ← one_mul ε]
    exact mul_le_mul (hψBound x) hC₁ (norm_nonneg _) zero_le_one
  have hErr₂ : ‖deriv ψ x • (g x - q x)‖ ≤ B * ε := by
    rw [norm_smul]
    exact mul_le_mul hB' hC₀ (norm_nonneg _) hB
  have hQ₀ : Q x - q x = ψ x • (g x - q x) := add_sub_cancel_left _ _
  have hQ₁ : deriv Q x - deriv q x =
      ψ x • (deriv g x - deriv q x) + deriv ψ x • (g x - q x) := by
    rw [hProd.deriv, add_sub_cancel_left]
  rw [hQ₀, hQ₁]
  refine ⟨hErr₀.trans hεBound, (norm_add_le _ _).trans ?_⟩
  calc
    _ ≤ ε + B * ε := add_le_add hErr₁ hErr₂
    _ = (B + 1) * ε := by ring
    _ = η := by dsimp only [ε]; field_simp

end WP.Spectral.RelativeGeodesic

end
