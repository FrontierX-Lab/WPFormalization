import Papers.WP.Proof.Spectral.Supercritical.PlanarScores.ScoreWindow
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseScaleBridge

/-! Uniform removal of large cusp types in the physical bounded-density
score window in the proof of Theorem 17.1. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.SupercriticalPlanarScore

open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open Filter Finset Set MeasureTheory
open scoped _root_.Topology BigOperators

universe u v w z

/-- The mean number of actual large-type waists in a bounded source score
window can be made uniformly small. The window includes all physical
lengths and its tilt is controlled by the original bounded density. -/
theorem actual_bounded_density_score_large_type_tail {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g : ℕ in atTop, (n g : ℝ) ≤ M * g)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 1 ≤ J ∧
      ∀ᶠ g in atTop,
        (∑ k ∈ Icc (J + 1) (n g),
          ∫ X : G.Moduli g (n g) (fun _ => 0),
            (H.planarCount X k (scoreWaistRadius g (n g) k t) : ℝ) ∂wpProbability G g (n g)) ≤ ε := by
  obtain ⟨xbar, hxbar, hX⟩ := (super_compact_weight_tail P).1 M hM
  let y := (xbar + xCritical) / 2
  have hy₀ : 0 ≤ y := by dsimp [y]; linarith [hxbar.1,Analysis.xCritical_pos_parameter]
  have hyc : y < xCritical := by dsimp [y]; linarith [hxbar.2]
  have hyx : xbar < y := by dsimp [y]; linarith [hxbar.2]
  obtain ⟨C,q,hC,hq,hWeight⟩ := (super_compact_weight_tail P).2 y ⟨hy₀,hyc⟩
  have hq₀ : 0 ≤ q := hq.1.le
  obtain ⟨A,hA,hMean⟩ := actual_planar_score_type_mean H T MI
  let Q := fun g : ℕ => primitivePlanarEffectiveScale g (n g)
  have hQ := Real.tendsto_sqrt_atTop.comp (primitive_planar_scale_tendsto_atTop n hFast)
  have hsmall : Tendsto (fun g => t / Real.sqrt (Q g)) atTop (𝓝 0) :=
    by
      simpa only [Function.comp_def, ← div_eq_mul_inv, mul_zero] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hQ).const_mul t
  have hE : Tendsto (fun g => Real.exp (t / Real.sqrt (Q g))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hsmall
  have hE₂ := hE.eventually (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
  have hXE : ∀ᶠ g in atTop, xbar * Real.exp (t / Real.sqrt (Q g)) < y := by
    have he := hE.const_mul xbar
    simp only [mul_one] at he
    exact he.eventually (eventually_lt_nhds hyx)
  have hnTop : Tendsto n atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hFast.eventually_ge_atTop (j : ℝ)] with g hg hj
    have hg₁ : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hs : 1 ≤ Real.sqrt (g : ℝ) := by simpa using Real.sqrt_le_sqrt hg₁
    have hj' := (le_div_iff₀ (zero_lt_one.trans_le hs)).mp hj
    have hJ : (j : ℝ) ≤ n g := (le_mul_of_one_le_right (by positivity) hs).trans hj'
    exact_mod_cast hJ
  have hBudget : ∀ᶠ g : ℕ in atTop, A ≤ min (2 * (g : ℝ) - 1) ((n g - 1 : ℕ) : ℝ) := by
    obtain ⟨J,hJ⟩ := exists_nat_ge (A + 2)
    filter_upwards [eventually_ge_atTop J, hnTop.eventually_ge_atTop J] with g hg hn
    have hg' : (J : ℝ) ≤ g := by exact_mod_cast hg
    have hn' : (J : ℝ) ≤ n g := by exact_mod_cast hn
    have hn₀ : 1 ≤ n g := by
      have hn₁ : (1 : ℝ) ≤ n g := by linarith
      exact_mod_cast hn₁
    refine le_min ?_ ?_
    · linarith
    · rw [Nat.cast_sub hn₀,Nat.cast_one]
      linarith
  let f := fun k : ℕ => (6 * t ^ 2 * C) * ((k : ℝ) ^ 2 * q ^ k)
  have hf₀ (k : ℕ) : 0 ≤ f k := by
    dsimp [f]
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (pow_nonneg hq.1.le _))
  have hqb : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.1.le]; exact hq.2
  have hf : Summable f := (summable_pow_mul_geometric_of_norm_lt_one 2 hqb).mul_left _
  intro ε hε
  have htail : Tendsto (fun L : ℕ => (∑' k, f k) - ∑ k ∈ range L, f k) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => ∑' k, f k) atTop (𝓝 (∑' k, f k)) :=
      tendsto_const_nhds
    simpa only [sub_self] using hc.sub hf.hasSum.tendsto_sum_nat
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (htail.eventually (eventually_lt_nhds hε))
  refine ⟨J+1,by omega,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hnTop.eventually_ge_atTop 2,
    hDensity,hBudget,hE₂,hXE] with g hg hn hD hB h₂ hx
  obtain ⟨hQpos,hMmean⟩ := hMean g (n g) hg hn hB
  have hXg := hX g (n g) hg (by omega) hD
  have htilt : primitiveSaddleX g (n g) * Real.exp (t / Real.sqrt (Q g)) ∈ Icc 0 y :=
    ⟨mul_nonneg hXg.1 (Real.exp_pos _).le,
      ((mul_le_mul_of_nonneg_right hXg.2 (Real.exp_pos _).le).trans hx.le)⟩
  let S := Finset.Icc (J+1+1) (n g)
  have hDis : Disjoint (range (J+2)) S := by
    apply Finset.disjoint_left.mpr
    intro k hk hK
    exact (not_le_of_gt (mem_range.mp hk)) (Finset.mem_Icc.mp hK).1
  have hAdd := hf.sum_le_tsum (range (J+2) ∪ S) (fun k _ => hf₀ k)
  rw [sum_union hDis] at hAdd
  have hS' : (∑ k ∈ S, f k) ≤ ε := by
    have hb := hJ (J+2) (by omega)
    linarith
  refine (sum_le_sum (s := S) (fun k hk => ?_)).trans hS'
  have hK := Finset.mem_Icc.mp hk
  have hk₂ : 2 ≤ k := by omega
  have hkm : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hKp : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr hkm
  have hs : ((k : ℝ) - 1)^2 ≤ (k : ℝ)^2 := pow_le_pow_left₀ hKp (by linarith) 2
  have hWt := hWeight _ htilt k hk₂
  have hw₀ : 0 ≤ generalPlanarTypeWeight P k (primitiveSaddleX g (n g) *
      Real.exp (t / Real.sqrt (Q g))) := general_planar_type_weight_nonneg P k _ htilt.1
  apply (hMmean k hk₂ hK.2 t ht).trans
  dsimp [f]
  calc
    _ ≤ 3 * t^2 * (k : ℝ)^2 * (C * q^k) * 2 := by gcongr
    _ = _ := by ring

end WP.V5.Stage1.SupercriticalPlanarScore
