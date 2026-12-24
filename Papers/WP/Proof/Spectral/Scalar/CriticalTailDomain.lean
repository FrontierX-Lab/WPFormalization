import Papers.WP.Proof.Spectral.Scalar.CriticalDeepChain

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open WP.V5.Task2.CriticalMoving WP.V5.Spectral Real Filter
open scoped Topology

/-- All seven literal domain conditions follow from the elementary linear budget. -/
theorem criticalTailDomain_of_budget (g n R m : ℕ) (hg : 3 ≤ g) (hn : n ≤ g)
    (hA : 128 * tailOrder R m * (n + 1) ≤ g) : CriticalTailDomain g n R m := by
  have ht1 : 1 ≤ tailOrder R m := by unfold tailOrder; omega
  have htg : 128 * tailOrder R m ≤ g := by nlinarith
  have htD : max m (R+1) ≤ tailOrder R m := by unfold tailOrder; omega
  have htg' : tailOrder R m + 3 ≤ g := by omega
  let N := factorialIndex g n
  let den : ℝ := 64*(n+1 : ℝ)
  let J := tailCutoff g n
  have hgN : g ≤ N := by dsimp [N,factorialIndex]; omega
  have hN3 : N ≤ 3*g := by dsimp [N,factorialIndex]; omega
  have hgD : g ≤ N-max m (R+1)+1 := by dsimp [N,factorialIndex]; omega
  have hden : 0 < den := by dsimp [den]; positivity
  have hd2 : (2 : ℝ) ≤ den := by dsimp [den]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hfloorEq : J = ⌊(N : ℝ)/den⌋₊ := tailCutoff_eq_floor g n
  have hfloor : (J : ℝ) ≤ (N : ℝ)/den := by rw [hfloorEq]; exact Nat.floor_le (by positivity)
  have hNlarge : 64*tailOrder R m*(n+1) ≤ N := by nlinarith
  have htcast : (tailOrder R m : ℝ) ≤ (N : ℝ)/den := by
    apply (le_div_iff₀ hden).2
    have hh : ((64*tailOrder R m*(n+1) : ℕ) : ℝ) ≤ N := by exact_mod_cast hNlarge
    dsimp [den]
    push_cast at hh
    nlinarith
  have htJ : tailOrder R m ≤ J := by
    rw [hfloorEq]
    exact (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (N : ℝ)/den)).2 (by exact_mod_cast htcast)
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast ht1.trans htJ
  have hfstrict : (N : ℝ) < ((J : ℝ)+1)*den := by
    apply (div_lt_iff₀ hden).1
    rw [hfloorEq]
    exact Nat.lt_floor_add_one _
  have hprod : den ≤ (J : ℝ)*den := le_mul_of_one_le_left hden.le hJ1
  have hlow : (N : ℝ)/(128*(n+1 : ℝ)) ≤ J := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 128*(n+1 : ℝ))).2
    dsimp [den] at hfstrict hprod
    nlinarith
  have hmul : (J : ℝ)*den ≤ N := (le_div_iff₀ hden).1 hfloor
  have h2J : 2*J ≤ N := by
    have h : (2 : ℝ)*(J : ℝ) ≤ N :=
      (mul_le_mul_of_nonneg_right hd2 (Nat.cast_nonneg J)).trans (by nlinarith [hmul])
    exact_mod_cast h
  exact ⟨hA,hgN,hN3,hgD,htJ,hlow,by omega⟩

set_option linter.unusedVariables false in
/-- The J.29 threshold is uniform in every allowed n,R,m; no fixed-order limit is used. -/
theorem critical_tail_domain_proved (M θ : ℝ) (hM : 1 ≤ M)
    (hθ : 0 < θ) (hquarter : θ < 1/4) (hsmall : θ < 1/(512*M^2)) :
    ∀ᶠ g : ℕ in atTop, 3 ≤ g ∧ ∀ n R m : ℕ, 1 ≤ m →
      (n+1 : ℝ) ≤ M*sqrt g →
      (tailOrder R m : ℝ) ≤ (g : ℝ)^θ → CriticalTailDomain g n R m := by
  have hM0 : 0 < M := by linarith
  have hδ : 0 < (1/2 : ℝ)-θ := by linarith [hsmall]
  have hp : Tendsto (fun g : ℕ => (128*M)*(g : ℝ)^(-((1/2 : ℝ)-θ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul (128*M)
  have hsmallpow := hp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlarge : ∀ᶠ g : ℕ in atTop, M^2 ≤ (g : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M^2))
  filter_upwards [eventually_ge_atTop (3 : ℕ), hsmallpow, hlarge] with g hg hpow hMg
  refine ⟨hg,?_⟩
  intro n R m _hm hn ht
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hs : 0 ≤ sqrt (g : ℝ) := sqrt_nonneg _
  have hs2 : (sqrt (g : ℝ))^2 = g := sq_sqrt hg0.le
  have hMs : M*sqrt (g : ℝ) ≤ g := by nlinarith [sq_nonneg (sqrt (g : ℝ)-M)]
  have hng : n ≤ g := by
    have h : (n : ℝ) ≤ g := by linarith
    exact_mod_cast h
  have hex : (g : ℝ)^(-((1/2 : ℝ)-θ))*(g : ℝ) = (g : ℝ)^θ*sqrt (g : ℝ) := by
    calc
      _ = (g : ℝ)^(-((1/2 : ℝ)-θ))*(g : ℝ)^(1 : ℝ) := by rw [rpow_one]
      _ = (g : ℝ)^(-((1/2 : ℝ)-θ)+1) := (rpow_add hg0 _ _).symm
      _ = (g : ℝ)^θ*(g : ℝ)^((1/2 : ℝ)) := by rw [← rpow_add hg0]; congr 1; ring
      _ = _ := by rw [← sqrt_eq_rpow]
  have hbudget : (128 : ℝ)*(tailOrder R m : ℝ)*(n+1 : ℝ) ≤ g := by
    calc
      _ ≤ 128*(g : ℝ)^θ*(M*sqrt (g : ℝ)) := by gcongr
      _ = ((128*M)*(g : ℝ)^(-((1/2 : ℝ)-θ)))*(g : ℝ) := by rw [mul_assoc (128*M),hex]; ring
      _ ≤ (g : ℝ) := by nlinarith
  exact criticalTailDomain_of_budget g n R m hg hng (by exact_mod_cast hbudget)

end WP.V5.Stage1.CriticalMovingNumerics
