import Papers.WP.Proof.V5.ShortCurves.Proofs.Nonstar.Complete

/-! The explicit PC7 rate for the actual same-G nonstar configuration count,
using the real orbit integral and the full finite budget grouping. -/

noncomputable section
universe u v w z
namespace WP.V5.Stage1.ShortNonstar
open Set Filter MeasureTheory RandomGeometry WP.External
open scoped Topology BigOperators

theorem actual_nonstar_expectation_explicit_rate
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T)
    (r : ℕ) (k : Fin r → ℕ) (lo hi : Fin r → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i ≤ hi i) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop →
      ∀ᶠ g : ℕ in atTop,
        (∫ X : G.Moduli g (n g) (fun _ => 0),
          (generalPlanarRemainderWindowSum T g (n g) r k
            (pantsWindowTest (generalPlanarStarScaledWindows r
              (primitivePlanarEffectiveScale g (n g)) lo hi)) X).toReal
          ∂(wpProbability G g (n g))) ≤ A/(n g : ℝ) := by
  obtain ⟨_C₁,C₂,_hC₁,hC₂,hfiber⟩ := nonstar_budget_fiber_explicit_rate T r k lo hi hlo hhi
  let K := ∑ i,k i
  let t : ℝ := 1+∑ i,hi i
  have ht : 0 < t := window_cap_pos r lo hi hlo hhi
  refine ⟨((K+1 : ℕ) : ℝ)*((r+1 : ℕ) : ℝ)*C₂,by positivity,?_⟩
  intro n hn
  have hnLarge := pants_fast_cusps_tendsto_atTop n hn
  have hq := primitive_planar_scale_tendsto_atTop n hn
  have hlength := primitive_planar_rescaled_length_tendsto_zero n hn t
  have hcollar : 0 < 2*Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by norm_num))
  filter_upwards [hfiber n hn,eventually_ge_atTop (2 : ℕ),
    hnLarge.eventually_ge_atTop (K+1), hq.eventually_gt_atTop 0,
    hlength.eventually (gt_mem_nhds hcollar)] with g hfg hg hng hqg hLg
  let I := generalPlanarStarScaledWindows r (primitivePlanarEffectiveScale g (n g)) lo hi
  have hN : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hL0 : 0 ≤ t/Real.sqrt (primitivePlanarEffectiveScale g (n g)) := by positivity
  have hsub : ∀ i, I i ⊆ Icc 0 (t/Real.sqrt (primitivePlanarEffectiveScale g (n g))) :=
    scaled_windows_subset r _ lo hi hlo hhi
  have hI : ∀ i, MeasurableSet (I i) := fun _ => measurableSet_Ioc
  rw [generalPlanarRemainder_real_moment_eq_sum T C MI hg (by dsimp [K] at hng; omega)
    I hI _ hL0 hLg hsub, generalPlanarRemainder_sum_by_budget T (by omega)]
  change (∑ a ∈ Finset.range (K+1), ∑ d ∈ Finset.range r,
      budgetFiberSum T g (n g) r k (by omega) a d I) ≤ _
  have heach (a : ℕ) (ha : a ∈ Finset.range (K+1))
      (d : ℕ) (hd : d ∈ Finset.range r) :
      budgetFiberSum T g (n g) r k (by omega) a d I ≤ C₂/(n g : ℝ) := by
    have hb := hfg hg a (by have := Finset.mem_range.mp ha; dsimp [K] at *; omega)
      d (Finset.mem_range.mp hd)
    exact hb.1.trans hb.2
  calc
    _ ≤ ∑ _a ∈ Finset.range (K+1), ∑ _d ∈ Finset.range r, C₂/(n g : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.sum_le_sum (fun d hd => heach a ha d hd)
    _ = ((K+1 : ℕ) : ℝ)*(r : ℝ)*(C₂/(n g : ℝ)) := by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ ((K+1 : ℕ) : ℝ)*((r+1 : ℕ) : ℝ)*(C₂/(n g : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ r)) (by positivity))
        (div_pos hC₂ hN).le
    _ = _ := by ring

end WP.V5.Stage1.ShortNonstar
