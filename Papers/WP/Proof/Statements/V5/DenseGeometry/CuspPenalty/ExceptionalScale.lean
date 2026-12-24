import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.ExceptionalWindow

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.ExceptionalBridge
open Set WP.RandomGeometry WP.V5.Stage1.ShortFS3

lemma epsilon_power_identity (ε : ℝ) (hε : 0 < ε) :
    Real.rpow ε (5/2 : ℝ)=ε^2*Real.sqrt ε := by
  have hh := Real.rpow_add hε (2 : ℝ) (1/2 : ℝ)
  norm_num only [show (2 : ℝ)+1/2=5/2 by norm_num] at hh
  simpa only [Real.rpow_eq_pow,Real.rpow_two,Real.sqrt_eq_rpow] using hh

/-- The original model mean/variance normalizations at the SAME integer
saddle give actual finite uniform inequalities, not new Source fields. -/
theorem scale_point (g n : ℕ) (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hu : denseEpsilon g n*Psi (primitiveSaddleX g n) ≤ 2)
    (hv : denseEpsilon g n^2*euler Psi (primitiveSaddleX g n) ≤ 2) :
    (n : ℝ)*denseEpsilon g n ≤ 4*(g : ℝ) ∧
      parentSigma g n*denseEpsilon g n ≤ 2*Real.sqrt (g : ℝ) ∧
      (n : ℝ)*parentSigma g n*Real.sqrt (n : ℝ)*Real.rpow (denseEpsilon g n) (5/2 : ℝ) ≤
        16*(g : ℝ)^2 := by
  let ε := denseEpsilon g n
  let σ := parentSigma g n
  let x := primitiveSaddleX g n
  have hs := source_saddle_spec g n hg hn
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hs.1.2)
  have hε1 : ε ≤ 1 := by
    have hh := div_nonneg hs.1.1.le Analysis.xCritical_pos_parameter.le
    dsimp only [ε,denseEpsilon]
    linarith
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgen : 0 ≤ 2*(g : ℝ)-1 := by linarith
  have hm := congrArg (fun t : ℝ => t*ε) hs.2
  rw [primitive_complexity g (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hm
  have hmean := mul_le_mul_of_nonneg_left hu hgen
  have hne : (n : ℝ)*ε ≤ 4*(g : ℝ) := by nlinarith only [hm,hmean,hε1]
  have heuler : 0 < euler Psi x :=
    mul_pos hs.1.1 (Analysis.Psi_deriv_pos_interior x ⟨hs.1.1.le,hs.1.2⟩)
  have hσ : σ^2=(2*(g : ℝ)-1)*euler Psi x := Real.sq_sqrt (mul_nonneg hgen heuler.le)
  have hv' := mul_le_mul_of_nonneg_left hv hgen
  have hsquare : (σ*ε)^2 ≤ (2*Real.sqrt (g : ℝ))^2 := by
    rw [mul_pow,hσ]
    have hgg := Real.sq_sqrt (show (0 : ℝ) ≤ g by positivity)
    nlinarith only [hv',hgg]
  have hσε : σ*ε ≤ 2*Real.sqrt (g : ℝ) :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hε.le) (by positivity)).mp hsquare
  have hroot : Real.sqrt ((n : ℝ)*ε) ≤ 2*Real.sqrt (g : ℝ) := by
    calc
      _ ≤ Real.sqrt (4*(g : ℝ)) := Real.sqrt_le_sqrt hne
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)];norm_num
  have hid : (n : ℝ)*σ*Real.sqrt (n : ℝ)*Real.rpow ε (5/2 : ℝ)=
      (σ*ε)*((n : ℝ)*ε)*Real.sqrt ((n : ℝ)*ε) := by
    rw [epsilon_power_identity ε hε,Real.sqrt_mul (Nat.cast_nonneg n)]
    ring
  refine ⟨hne,hσε,?_⟩
  rw [hid]
  calc
    _ ≤ (2*Real.sqrt (g : ℝ))*(4*(g : ℝ))*(2*Real.sqrt (g : ℝ)) := by gcongr
    _ = _ := by nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ g by positivity)]

/-- An arbitrary positive epsilon cutoff is met uniformly before all g,n.
The resulting master inequality uses the original model sigma and epsilon. -/
theorem uniform_master (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ g n : ℕ, 2 ≤ g → K*(g : ℝ) ≤ n →
      2 ≤ n ∧ 0 < denseEpsilon g n ∧ denseEpsilon g n ≤ 1 ∧ denseEpsilon g n ≤ τ ∧
      (n : ℝ)*parentSigma g n*Real.sqrt (n : ℝ)*Real.rpow (denseEpsilon g n) (5/2 : ℝ) ≤
        16*(g : ℝ)^2 := by
  obtain ⟨a,ha,hac,hunit⟩ := unit_window
  let t := min τ (1/2 : ℝ)
  have ht : 0 < t := lt_min hτ (by norm_num)
  have ht1 : t ≤ 1/2 := min_le_right _ _
  let x₀ := max a (xCritical*(1-t))
  have hx0 : 0 < x₀ := ha.trans_le (le_max_left _ _)
  have hx0c : x₀ < xCritical := max_lt_iff.mpr ⟨hac,by
    have hh := mul_lt_mul_of_pos_left (show 1-t<1 by linarith) Analysis.xCritical_pos_parameter
    simpa only [mul_one] using hh⟩
  obtain ⟨K,hK,hwindow⟩ := GenusBridge.saddle_above x₀ hx0 hx0c
  refine ⟨K,hK,?_⟩
  intro g n hg hn
  obtain ⟨hn2,hx⟩ := hwindow g n hg hn
  have hxa : primitiveSaddleX g n ∈ Ioo a xCritical := ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩
  have hu := hunit _ hxa
  have hε : 0 < denseEpsilon g n :=
    sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hεt : denseEpsilon g n ≤ t := by
    have hleft : xCritical*(1-t) ≤ x₀ := le_max_right _ _
    have hh : 1-t ≤ primitiveSaddleX g n/xCritical := (le_div_iff₀ Analysis.xCritical_pos_parameter).mpr (by
      simpa only [mul_comm] using hleft.trans hx.1.le)
    dsimp only [denseEpsilon]
    linarith
  exact ⟨hn2,hε,(hεt.trans ht1).trans (by norm_num),hεt.trans (min_le_left _ _),
    (scale_point g n hg hn2 hu.1 hu.2).2.2⟩

end WP.V5.DenseGeometry.ExceptionalBridge
