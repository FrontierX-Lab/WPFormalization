import Mathlib
import Papers.WP.Proof.Analysis.Cohomology.ParametricCompactIntegral

noncomputable section
set_option autoImplicit false
namespace WP.Analysis.Classical

open Filter Set MeasureTheory
open scoped Topology ContDiff

private theorem cutoff_term (n : ℕ) (a : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ k : ℕ, iteratedDeriv k f 0 = if k = n then a else 0) ∧
      (∀ k : ℕ, ∃ b : ℝ, ∀ x, ‖iteratedDeriv k f x‖ ≤ b) ∧
      ∀ k : ℕ, k < n → ∀ x, ‖iteratedDeriv k f x‖ ≤ (1 / 2 : ℝ) ^ n := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,one_pos,by norm_num⟩
  let F : ℝ → ℝ := fun x => a / n.factorial * x ^ n * χ x
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul (contDiff_id.pow n)).mul χ.contDiff
  have hb (k : ℕ) : ∃ C, ∀ x, ‖iteratedDeriv k F x‖ ≤ C := by
    have hs : HasCompactSupport (iteratedDeriv k F) := by
      induction k with
      | zero =>
        rw [iteratedDeriv_zero]
        exact χ.hasCompactSupport.mul_left (f := fun x => a / n.factorial * x ^ n)
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact hs.exists_bound_of_continuous (hF.continuous_iteratedDeriv _ (by simp))
  choose C hC using hb
  have he : ∀ᶠ r : ℝ in atTop, ∀ k ∈ Finset.range n,
      r ^ k * C k ≤ r ^ n * (1 / 2 : ℝ) ^ n := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have ht := tendsto_pow_atTop (α := ℝ) (show n - k ≠ 0 by omega)
    filter_upwards [ht.eventually (eventually_ge_atTop (C k / (1 / 2 : ℝ) ^ n)),
      eventually_ge_atTop (1 : ℝ)] with r hr hr'
    have hr₀ : 0 < r := zero_lt_one.trans_le hr'
    calc
      _ ≤ r ^ k * (r ^ (n-k) * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hr) (by positivity)
      _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hk'.le]
  obtain ⟨r,hr,hr'⟩ := (he.and (eventually_gt_atTop (0 : ℝ))).exists
  let g : ℝ → ℝ := fun x => (r ^ n)⁻¹ * F (r * x)
  have hd (k : ℕ) (x : ℝ) : ‖iteratedDeriv k g x‖ ≤ (r ^ n)⁻¹ * (r ^ k * C k) := by
    have hf : ContDiff ℝ k (fun x => F (r * x)) :=
      (hF.of_le (by simp)).comp (contDiff_const.mul contDiff_id)
    unfold g
    rw [iteratedDeriv_const_mul _ hf.contDiffAt,
      iteratedDeriv_comp_const_mul (hF.of_le (by simp)) r, norm_mul,norm_mul,
      Real.norm_of_nonneg (show 0 ≤ (r ^ n)⁻¹ by positivity),
      Real.norm_of_nonneg (show 0 ≤ r ^ k by positivity)]
    gcongr
    exact hC _ _
  refine ⟨g,contDiff_const.mul (hF.comp (contDiff_const.mul contDiff_id)),?_,
    fun k => ⟨_,hd k⟩,fun k hk x => (hd k x).trans ?_⟩
  · have hχ : g =ᶠ[𝓝 0] (fun x => a / n.factorial * x ^ n) := by
      have hv : Tendsto (fun x : ℝ => r * x) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul r
      filter_upwards [hv.eventually (Metric.closedBall_mem_nhds 0 χ.rIn_pos)] with x hx
      dsimp [g,F]
      rw [χ.one_of_mem_closedBall hx,mul_pow]
      field_simp
    intro k
    rw [hχ.iteratedDeriv_eq k,iteratedDeriv_const_mul _ (contDiffAt_id.pow n),
      iteratedDeriv_pow]
    rcases lt_trichotomy k n with hk|rfl|hk
    · simp [hk.ne,zero_pow (show n - k ≠ 0 by omega)]
    · simp [Nat.descFactorial_self, Nat.factorial_ne_zero]
    · simp [hk.ne',Nat.descFactorial_eq_zero_iff_lt.mpr hk]
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact hr k (Finset.mem_range.mpr hk)

private theorem real_jets (c : ℕ → ℝ) :
    ∃ G : ℕ → ℝ → ℝ, (∀ k x, HasDerivAt (G k) (G (k + 1) x) x) ∧
      ∀ k, G k 0 = c k := by
  choose f hf h0 hb hs using fun n => cutoff_term n (c n)
  choose C hC using hb
  let u : ℕ → ℕ → ℝ := fun k n => if k < n then (1 / 2 : ℝ) ^ n else C n k
  have hsum (k : ℕ) : Summable (u k) := by
    have he : u k =ᶠ[atTop] fun n => (1 / 2 : ℝ) ^ n :=
      (eventually_gt_atTop k).mono fun n hn => by simp [u, hn]
    exact (summable_congr_atTop he).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hbound (k n : ℕ) (x : ℝ) : ‖iteratedDeriv k (f n) x‖ ≤ u k n := by
    unfold u
    split
    · exact hs n k ‹_› x
    exact hC n k x
  refine ⟨fun k x => ∑' n, iteratedDeriv k (f n) x,?_,?_⟩
  · intro k x
    refine hasDerivAt_tsum (g := fun n => iteratedDeriv k (f n))
      (g' := fun n => iteratedDeriv (k+1) (f n)) (y₀ := 0)
      (hsum (k + 1)) ?_ (hbound (k + 1))
      ((hsum k).of_norm_bounded fun n => hbound k n 0) x
    intro n y
    rw [iteratedDeriv_succ]
    have hd := (hf n).differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)
    exact (hd y).hasDerivAt
  · intro k
    simp [h0]

private def step (f : ℝ → ℝ) (x : ℝ) :=
  (∫ t in Icc (0 : ℝ) 1, deriv (deriv f) (t * x)) / 2

private theorem step_spec (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) (he : Function.Even f) :
    ContDiff ℝ ∞ (step f) ∧ Function.Even (step f) ∧
    ∀ x : ℝ, HasDerivAt f (2 * x * step f x) x := by
  have hd : ContDiff ℝ ∞ (deriv f) := (h.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv f)) := (hd.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have hx (x : ℝ) := (h.differentiable (by simp) x).hasDerivAt
  have ho : Function.Odd (deriv f) := by
    intro x
    have hu := (hx (-x)).comp x (hasDerivAt_id' x).neg
    rw [show (f ∘ fun y : ℝ => -y) = f from funext he] at hu
    linarith only [hu.unique (hx x)]
  have hp (x : ℝ) : deriv f x = 2 * x * step f x := by
    have hb : Continuous (fun t : ℝ => deriv (deriv f) (t*x) * x) :=
      (hdd.continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
    have ht' (t : ℝ) : HasDerivAt (fun y => deriv f (y*x)) (deriv (deriv f) (t*x) * x) t := by
      have h₁ : HasDerivAt (fun y => y * x) x t := by
        simpa using (hasDerivAt_id' t).mul_const x
      exact HasDerivAt.comp (h₂ := deriv f) t
        (hd.differentiable (by simp) (t*x)).hasDerivAt h₁
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ht' t) (hb.intervalIntegrable 0 1)
    simp only [one_mul,zero_mul,ho.map_zero,sub_zero] at ht
    unfold step
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      ← ht,intervalIntegral.integral_mul_const]
    ring
  refine ⟨?_,?_,fun x => by rw [← hp]; exact hx x⟩
  · exact (CompactPlanePrimitive.contDiff_infty_setIntegral_compact
      (fun p : ℝ × ℝ => deriv (deriv f) (p.2 * p.1))
      (hdd.comp (contDiff_snd.mul contDiff_fst)) isCompact_Icc).div_const 2
  intro x
  by_cases hz : x = 0
  · simp [hz]
  have heq := ho x
  rw [hp,hp] at heq
  exact mul_left_cancel₀ hz (by linarith only [heq])

private def tower (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k + 1 => step (tower f k)

/-- Whitney 1943, printed pp.159-160, with the ordinary smooth globalization
recorded in the Stage 1 review. The extension is constructed by matching the
jets of the right half-line at zero. See root-source-review/smooth-even-square-factor.md. -/
theorem smooth_even_square_factor (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤:ℕ∞) f) (heven : Function.Even f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤:ℕ∞) g ∧ ∀ x : ℝ, g (x^2)=f x := by
  have hs (k : ℕ) : ContDiff ℝ ∞ (tower f k) ∧ Function.Even (tower f k) := by
    induction k with
    | zero => exact ⟨hf,heven⟩
    | succ k ih =>
      obtain ⟨h₁,h₂,_⟩ := step_spec _ ih.1 ih.2
      exact ⟨h₁,h₂⟩
  obtain ⟨G,hG,h0⟩ := real_jets (fun n => tower f n 0)
  let F (k : ℕ) (x : ℝ) := if x < 0 then G k x else tower f k (Real.sqrt x)
  have hc (k : ℕ) : Continuous (F k) := by
    refine continuous_if ?_ (continuous_iff_continuousAt.mpr
      (fun x => (hG k x).continuousAt)).continuousOn
      ((hs k).1.continuous.comp Real.continuous_sqrt).continuousOn
    change ∀ x ∈ frontier (Iio (0 : ℝ)), G k x = tower f k (Real.sqrt x)
    simp [h0]
  have hd (k : ℕ) (x : ℝ) (hx : x ≠ 0) : HasDerivAt (F k) (F (k+1) x) x := by
    rcases hx.lt_or_gt with hl|hr
    · have hv (j : ℕ) : F j =ᶠ[𝓝 x] G j :=
        (gt_mem_nhds hl).mono fun y hy => by simp [F,show y < 0 from hy]
      rw [(hv (k+1)).eq_of_nhds]
      exact (hG k x).congr_of_eventuallyEq (hv k)
    have hv (j : ℕ) : F j =ᶠ[𝓝 x] fun y => tower f j (Real.sqrt y) :=
      (lt_mem_nhds hr).mono fun y hy => by simp [F,not_lt.mpr (le_of_lt hy)]
    rw [(hv (k+1)).eq_of_nhds]
    apply HasDerivAt.congr_of_eventuallyEq _ (hv k)
    have h := (step_spec _ (hs k).1 (hs k).2).2.2 (Real.sqrt x)
    have he := HasDerivAt.comp (h₂ := tower f k) x h (Real.hasDerivAt_sqrt hx)
    have hp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hr
    rw [show 2 * Real.sqrt x * step (tower f k) (Real.sqrt x) * (1 / (2 * Real.sqrt x)) =
      step (tower f k) (Real.sqrt x) by field_simp] at he
    exact he
  have hF (k : ℕ) (x : ℝ) : HasDerivAt (F k) (F (k+1) x) x := by
    by_cases hx : x = 0
    · subst x
      exact hasDerivAt_of_hasDerivAt_of_ne (hd k) (hc k).continuousAt (hc (k+1)).continuousAt
    exact hd k x hx
  refine ⟨F 0, contDiff_infty.mpr ?_,?_⟩
  · suffices ∀ n k : ℕ, ContDiff ℝ n (F k) from fun n => this n 0
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      intro k
      rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      refine ⟨fun x => (hF k x).differentiableAt,by simp,?_⟩
      rw [show deriv (F k) = F (k+1) from funext fun x => (hF k x).deriv]
      exact ih _
  · intro x
    simp only [F,not_lt.mpr (sq_nonneg x),ite_false,tower,Real.sqrt_sq_eq_abs]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,heven]

end WP.Analysis.Classical
