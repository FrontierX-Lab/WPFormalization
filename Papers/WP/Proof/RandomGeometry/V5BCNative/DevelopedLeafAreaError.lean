import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedAbscissaTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The annealed nearest-leaf error in [31, (74)]. The two actual depth
tails need only marginal estimates on the same full-area sample. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology ENNReal UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC

private def leafScaleBase (n : ℕ) : ℝ := (n : ℝ)+1

private theorem leafScaleBase_pos (n : ℕ) : 0 < leafScaleBase n := by
  unfold leafScaleBase
  positivity

private theorem leafScaleBase_tendsto : Tendsto leafScaleBase atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  dsimp [leafScaleBase]
  linarith

private theorem leaf_depth_threshold_tendsto :
    Tendsto (fun n => leafScaleBase n ^ (1/8:ℝ)) atTop atTop := by
  have hLog : Tendsto (fun n => Real.log (leafScaleBase n) * (1/8:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have h := (tendsto_atTop.1 (Real.tendsto_log_atTop.comp leafScaleBase_tendsto)) (8*b)
    filter_upwards [h] with n hn
    change 8*b ≤ Real.log (leafScaleBase n) at hn
    linarith
  apply (Real.tendsto_exp_atTop.comp hLog).congr
  intro n
  exact (Real.rpow_def_of_pos (leafScaleBase_pos n) _).symm

private theorem leaf_scaled_depth_bound_tendsto :
    Tendsto (fun n => leafScaleBase n ^ (-(1/8):ℝ)) atTop (𝓝 0) := by
  have hLog : Tendsto (fun n => -(Real.log (leafScaleBase n) * (1/8:ℝ))) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    have he := (tendsto_atTop.1 (Real.tendsto_log_atTop.comp leafScaleBase_tendsto)) (-8*b)
    filter_upwards [he] with n hn
    change -8*b ≤ Real.log (leafScaleBase n) at hn
    linarith
  apply (Real.tendsto_exp_atBot.comp hLog).congr
  intro n
  change Real.exp (-(Real.log (leafScaleBase n) * (1/8:ℝ))) = leafScaleBase n ^ (-(1/8):ℝ)
  rw [Real.rpow_def_of_pos (leafScaleBase_pos n),mul_neg]

private theorem leaf_log_sq_bound (n : ℕ) :
    Real.log (leafScaleBase n) ^ 2 ≤ 256 * leafScaleBase n ^ (1/8:ℝ) := by
  let x := leafScaleBase n
  have hx : 0 < x := leafScaleBase_pos n
  have hx₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hg := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1/16:ℝ))
  rw [Real.log_rpow hx] at hg
  have hL : Real.log x ≤ 16 * x^(1/16:ℝ) := by linarith
  have h := pow_le_pow_left₀ (Real.log_nonneg hx₁) hL 2
  calc
    Real.log x ^ 2 ≤ (16 * x^(1/16:ℝ))^2 := h
    _ = 256 * x^(1/8:ℝ) := by
      rw [mul_pow,← Real.rpow_natCast (x^(1/16:ℝ)) 2,← Real.rpow_mul hx.le]
      norm_num

/-- Fixed multiples of the two original depths and a deterministic
error that vanishes at the metric scale suffice for the original limit. -/
theorem annealed_nearest_leaf_tail_of_scaled_error_along_sizes {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (D V W : ∀ n, Ω n → ℝ) (F : ∀ n, Set (Ω n))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (E : ℕ → ℝ)
    (hF : Tendsto (fun n => P n (F n)ᶜ) atTop (𝓝 0))
    (hV : ∀ n (t : ℝ), 0 ≤ t → P n {ω | t < V n ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    (hW : ∀ n (t : ℝ), 0 ≤ t → P n {ω | t < W n ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    (hE : Tendsto (fun n : ℕ => ((size n:ℝ)+1) ^ (-(1/4):ℝ) * E n) atTop (𝓝 0))
    (hDistance : ∀ n ω, ω ∈ F n → D n ω ≤ a * V n ω + b * W n ω + E n) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P n {ω | ε < ((size n:ℝ)+1) ^ (-(1/4):ℝ) * D n ω}) atTop (𝓝 0) := by
  intro ε hε
  let u (n : ℕ) := leafScaleBase (size n) ^ (1/8:ℝ)
  have hTail : Tendsto (fun n => ENNReal.ofReal (Real.exp (-u n))) atTop (𝓝 0) := by
    have hE := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (leaf_depth_threshold_tendsto.comp hSizes))
    change Tendsto (fun n => Real.exp (-u n)) atTop (𝓝 0) at hE
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hE
  have hMass : Tendsto (fun n => P n (F n)ᶜ + (ENNReal.ofReal (Real.exp (-u n)) +
      ENNReal.ofReal (Real.exp (-u n)))) atTop (𝓝 0) := by
    simpa only [add_zero] using hF.add (hTail.add hTail)
  have hScalar : Tendsto (fun n => (a+b)*leafScaleBase (size n)^(-(1/8):ℝ) +
      leafScaleBase (size n)^(-(1/4):ℝ)*E n) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => leafScaleBase (size n)^(-(1/4):ℝ)*E n) atTop (𝓝 0) at hE
    simpa only [mul_zero,zero_add,Function.comp_def] using ((leaf_scaled_depth_bound_tendsto.const_mul (a+b)).comp hSizes).add hE
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMass
    (Filter.Eventually.of_forall fun _ => bot_le)
  filter_upwards [hScalar.eventually (gt_mem_nhds hε)] with n hSmall
  have hU : 0 ≤ u n := (Real.rpow_pos_of_pos (leafScaleBase_pos (size n)) _).le
  have hScale : 0 ≤ leafScaleBase (size n) ^ (-(1/4):ℝ) := (Real.rpow_pos_of_pos (leafScaleBase_pos (size n)) _).le
  let Bad : Set (Ω n) := (F n)ᶜ ∪ ({ω | u n < V n ω} ∪ {ω | u n < W n ω})
  have hSub : {ω | ε < leafScaleBase (size n) ^ (-(1/4):ℝ) * D n ω} ⊆ Bad := by
    intro ω hω
    by_contra hB
    have hG : ω ∈ F n := by by_contra h; exact hB (Or.inl h)
    have h₁ : V n ω ≤ u n := le_of_not_gt fun h => hB (Or.inr (Or.inl h))
    have h₂ : W n ω ≤ u n := le_of_not_gt fun h => hB (Or.inr (Or.inr h))
    have hC := hDistance n ω hG
    have hB' : D n ω ≤ (a+b)*u n + E n := by
      rw [add_mul]
      exact hC.trans (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)) le_rfl)
    have hD := mul_le_mul_of_nonneg_left hB' hScale
    change ε < leafScaleBase (size n) ^ (-(1/4):ℝ) * D n ω at hω
    have hh : leafScaleBase (size n) ^ (-(1/4):ℝ) * ((a+b)*u n + E n) =
        (a+b)*leafScaleBase (size n)^(-(1/8):ℝ) + leafScaleBase (size n)^(-(1/4):ℝ)*E n := by
      rw [mul_add,mul_left_comm (leafScaleBase (size n) ^ (-(1/4):ℝ)) (a+b)]
      dsimp only [u]
      rw [← Real.rpow_add (leafScaleBase_pos (size n))]
      norm_num
    rw [hh] at hD
    exact (not_lt_of_ge hD) (hSmall.trans hω)
  apply (measure_mono hSub).trans
  calc
    P n Bad ≤ P n (F n)ᶜ + P n ({ω | u n < V n ω} ∪ {ω | u n < W n ω}) := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add (hV n (u n) hU) (hW n (u n) hU)))


/-- The natural-size form of the original nearest-leaf estimate. -/
theorem annealed_nearest_leaf_tail_of_scaled_error {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (D V W : ∀ n, Ω n → ℝ) (F : ∀ n, Set (Ω n))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (E : ℕ → ℝ)
    (hF : Tendsto (fun n => P n (F n)ᶜ) atTop (𝓝 0))
    (hV : ∀ n (t : ℝ), 0 ≤ t → P n {ω | t < V n ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    (hW : ∀ n (t : ℝ), 0 ≤ t → P n {ω | t < W n ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    (hE : Tendsto (fun n : ℕ => ((n:ℝ)+1) ^ (-(1/4):ℝ) * E n) atTop (𝓝 0))
    (hDistance : ∀ n ω, ω ∈ F n → D n ω ≤ a * V n ω + b * W n ω + E n) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P n {ω | ε < ((n:ℝ)+1) ^ (-(1/4):ℝ) * D n ω}) atTop (𝓝 0) := by
  exact annealed_nearest_leaf_tail_of_scaled_error_along_sizes P id tendsto_id D V W F
    a b ha hb E hF hV hW hE hDistance

/-- If the original developed sample obeys the two depth tails and the
nearest-leaf estimate on a high-probability event, the exact rescaled
annealed distance tends to zero. No independence between the depths or
the event is used. -/
theorem annealed_nearest_leaf_tail_of_developed_depths {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (D V W : ∀ n, Ω n → ℝ) (F : ∀ n, Set (Ω n))
    (hF : Tendsto (fun n => P n (F n)ᶜ) atTop (𝓝 0))
    (hV : ∀ n (t : ℝ), 0 ≤ t → P n {ω | t < V n ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    (hW : ∀ n (t : ℝ), 0 ≤ t → P n {ω | t < W n ω} ≤ ENNReal.ofReal (Real.exp (-t)))
    (hDistance : ∀ n ω, ω ∈ F n → D n ω ≤ V n ω + W n ω + 18 * (Real.log ((n:ℝ)+1))^2) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P n {ω | ε < ((n:ℝ)+1) ^ (-(1/4):ℝ) * D n ω}) atTop (𝓝 0) := by
  let E (n : ℕ) := 18 * (Real.log ((n:ℝ)+1))^2
  have hE : Tendsto (fun n => leafScaleBase n^(-(1/4):ℝ)*E n) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n => (18*256:ℝ)*leafScaleBase n^(-(1/8):ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using leaf_scaled_depth_bound_tendsto.const_mul (18*256:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun n => mul_nonneg (Real.rpow_nonneg (leafScaleBase_pos n).le _) (by dsimp [E]; positivity))
    intro n
    calc
      _ ≤ leafScaleBase n^(-(1/4):ℝ) * (18*(256*leafScaleBase n^(1/8:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (leaf_log_sq_bound n) (by norm_num))
          (Real.rpow_nonneg (leafScaleBase_pos n).le _)
      _ = _ := by
        rw [←mul_assoc (18:ℝ),mul_left_comm,←Real.rpow_add (leafScaleBase_pos n)]
        norm_num
  exact annealed_nearest_leaf_tail_of_scaled_error P D V W F 1 1 zero_le_one zero_le_one E
    hF hV hW hE (fun n ω h => by simpa only [one_mul] using hDistance n ω h)

open WP.V5.Local.Representation ProbabilityTheory

/-- Apply the annealed estimate to precisely the joint surface, area point,
and nearest leaf time of the original (Y.13) kernel. -/
theorem actual_leafTime_annealed_distance_of_developed_depths {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun ω => times n ω i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leafRepresentative : ∀ n, Ω n → I → ℍ)
    (V W : ∀ n, Ω n × (I × ℍ) → ℝ) (F : ∀ n, Set (Ω n × (I × ℍ))) :
    let ρ n := WP.V5.Brownian.fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    letI (n : ℕ) := WP.V5.Brownian.fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n)
      (hTimes n) (contourTime n) (hContour n)
    let μ n := P n ⊗ₘ ρ n
    let D (n : ℕ) (w : Ω n × (I × ℍ)) := orbitDistance (Γ n w.1).val w.2.2
      (leafRepresentative n w.1 w.2.1)
    Tendsto (fun n => μ n (F n)ᶜ) atTop (𝓝 0) →
    (∀ n (t : ℝ), 0 ≤ t → μ n {w | t < V n w} ≤ ENNReal.ofReal (Real.exp (-t))) →
    (∀ n (t : ℝ), 0 ≤ t → μ n {w | t < W n w} ≤ ENNReal.ofReal (Real.exp (-t))) →
    (∀ n w, w ∈ F n → D n w ≤ V n w + W n w + 18 * (Real.log ((n:ℝ)+1))^2) →
    ∀ ε > (0:ℝ), Tendsto (fun n => μ n {w | ε < (((n+1:ℕ):ℝ)) ^ (-(1/4):ℝ) * D n w}) atTop (𝓝 0) := by
  intro ρ μ D hF hV hW hD ε hε
  simpa only [Nat.cast_add,Nat.cast_one] using
    annealed_nearest_leaf_tail_of_developed_depths μ D V W F hF hV hW hD ε hε

end WP.V5.Brownian.BC
