import Papers.WP.Proof.Spectral.Supercritical.ActualRates.MovingScoreLaw
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequenceExtension

/-! Compactness removes the density-subsequence restriction in Section 17. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.SupercriticalPlanarScore
open WP WP.External WP.Probability WP.RandomGeometry WP.V5.Stage1.GenusReindex
open Filter Set MeasureTheory
open scoped ENNReal NNReal _root_.Topology

private def fourthRoot (g : ℕ) : ℝ := Real.sqrt (Real.sqrt g)

/-- An integer background for the unused genera. The additional fourth
root term keeps the fast-cusp regime even at limiting density zero. -/
private def densityBackground (l : ℝ) (g : ℕ) : ℕ :=
  ⌊(l + (fourthRoot g)⁻¹)*(g:ℝ)⌋₊

private theorem density_background (l : ℝ) (hl : 0 ≤ l) :
    Tendsto (fun g : ℕ => (densityBackground l g : ℝ)/g) atTop (𝓝 l) ∧
      Tendsto (fun g : ℕ => (densityBackground l g : ℝ)/Real.sqrt g) atTop atTop := by
  have hNat : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hFourth : Tendsto fourthRoot atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hNat)
  have he (g : ℕ) :
      (densityBackground l g : ℝ) ≤ (l + (fourthRoot g)⁻¹)*(g:ℝ) ∧
      (l + (fourthRoot g)⁻¹)*(g:ℝ) < (densityBackground l g : ℝ)+1 := by
    exact ⟨Nat.floor_le (by unfold fourthRoot; positivity),Nat.lt_floor_add_one _⟩
  constructor
  · have hL : Tendsto (fun g => l+(fourthRoot g)⁻¹) atTop (𝓝 l) := by
      simpa using (tendsto_inv_atTop_zero.comp hFourth).const_add l
    have hL' : Tendsto (fun g => l+(fourthRoot g)⁻¹-(g:ℝ)⁻¹) atTop (𝓝 l) := by
      simpa using hL.sub (tendsto_inv_atTop_zero.comp hNat)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL' hL
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
      have hg' : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
      apply (le_div_iff₀ hg').mpr
      rw [sub_mul,inv_mul_cancel₀ hg'.ne']
      linarith only [(he g).2]
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
      have hg' : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
      exact (div_le_iff₀ hg').mpr (he g).1
  · apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_right _ (-1) hFourth)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hg' : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
    have hS := Real.sqrt_pos.mpr hg'
    have hS₁ : 1 ≤ Real.sqrt (g:ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ g by exact_mod_cast hg)
    have hSQ : Real.sqrt (g:ℝ)*Real.sqrt g = (g:ℝ) := Real.mul_self_sqrt hg'.le
    have hFQ : fourthRoot g*fourthRoot g = Real.sqrt (g:ℝ) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hF : 0 < fourthRoot g := Real.sqrt_pos.mpr hS
    have hId : fourthRoot g*Real.sqrt (g:ℝ) = (fourthRoot g)⁻¹*(g:ℝ) := by
      calc
        _ = (fourthRoot g)⁻¹*((fourthRoot g*fourthRoot g)*Real.sqrt (g:ℝ)) := by
          field_simp
        _ = _ := by rw [hFQ,hSQ]
    change fourthRoot g - 1 ≤ (densityBackground l g : ℝ)/Real.sqrt g
    apply (le_div_iff₀ hS).mpr
    rw [sub_mul,one_mul,hId]
    nlinarith only [(he g).2, mul_nonneg hl hg'.le, hS₁]

private theorem strictMono_extend_eventually (g m m₀ : ℕ → ℕ) (hg : StrictMono g)
    (p : ℕ → ℕ → Prop)
    (hm : ∀ᶠ i in atTop, p (g i) (m i)) (h₀ : ∀ᶠ j in atTop, p j (m₀ j)) :
    ∀ᶠ j in atTop, p j (Function.extend g m m₀ j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h₀
  filter_upwards [eventually_ge_atTop (max J (g N))] with j hj
  by_cases h : ∃i,g i=j
  · obtain ⟨i,rfl⟩ := h
    rw [hg.injective.extend_apply m m₀ i]
    exact hN i (hg.le_iff_le.mp ((le_max_right J (g N)).trans hj))
  · rw [Function.extend_apply' m m₀ j h]
    exact hJ j ((le_max_left J (g N)).trans hj)

private theorem strictMono_extend_fast (g m m₀ : ℕ → ℕ) (hg : StrictMono g)
    (hm : Tendsto (fun i => (m i : ℝ)/Real.sqrt (g i)) atTop atTop)
    (h₀ : Tendsto (fun j => (m₀ j : ℝ)/Real.sqrt j) atTop atTop) :
    Tendsto (fun j => ((Function.extend g m m₀ j : ℕ) : ℝ)/Real.sqrt j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  exact strictMono_extend_eventually g m m₀ hg (fun j k => b ≤ (k:ℝ)/Real.sqrt j)
    (hm.eventually_ge_atTop b) (h₀.eventually_ge_atTop b)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include T C MI in
/-- The original all-type physical score law in the full fast-cusp,
bounded-density regime. The genus may follow any sequence going to
infinity, and no limiting cusp density is required. -/
theorem original_supercritical_score_poisson_bounded_density (gs ns : ℕ → ℕ)
    (hgs : Tendsto gs atTop atTop)
    (hfast : Tendsto (fun i => (ns i : ℝ)/Real.sqrt (gs i)) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ i in atTop, (ns i : ℝ) ≤ M*(gs i:ℝ))
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q) :
    LawConverges (fun i => wpProbability G (gs i) (ns i))
      (fun _i X => originalSupercriticalScorePoint H X) Q id := by
  intro f
  let L := ∫ ξ : PointMeasure ℝ≥0, f ξ ∂(Q : Measure _)
  let A (g n : ℕ) := ∫ X : G.Moduli g n (fun _ => 0), f (originalSupercriticalScorePoint H X) ∂wpProbability G g n
  change Tendsto (fun i => A (gs i) (ns i)) atTop (𝓝 L)
  by_contra hbad
  rw [Metric.tendsto_nhds] at hbad
  push Not at hbad
  obtain ⟨ε,hε,hfreq⟩ := hbad
  have hcompact : ∀ᶠ i in atTop, (ns i : ℝ)/(gs i:ℝ) ∈ Icc 0 M := by
    filter_upwards [hgs.eventually_ge_atTop (1:ℕ),hDensity] with i hg hi
    have hp : (0:ℝ) < gs i := by exact_mod_cast (show 0 < gs i by omega)
    exact ⟨by positivity,(div_le_iff₀ hp).mpr hi⟩
  obtain ⟨u,hu,huBad⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hcompact)
  obtain ⟨v,hv,hgv⟩ := strictMono_subseq_of_tendsto_atTop (hgs.comp hu.tendsto_atTop)
  have hvMem (i : ℕ) : (ns (u (v i)) : ℝ)/(gs (u (v i)) : ℝ) ∈ Icc 0 M :=
    (huBad (v i)).2
  obtain ⟨l,hl,w,hw,hlim⟩ := isCompact_Icc.tendsto_subseq hvMem
  let η : ℕ → ℕ := (u ∘ v) ∘ w
  have hη : StrictMono η := (hu.comp hv).comp hw
  have hgη : StrictMono (gs ∘ η) := hgv.comp hw
  let m := Function.extend (gs ∘ η) (ns ∘ η) (densityBackground l)
  obtain ⟨hbase,hbaseFast⟩ := density_background l hl.1
  have hm : Tendsto (fun j => (m j:ℝ)/j) atTop (𝓝 l) :=
    strictMono_extend_limit (gs ∘ η) (ns ∘ η) (densityBackground l) hgη
      (fun g n => (n:ℝ)/g) l hlim hbase
  have hmFast : Tendsto (fun j => (m j:ℝ)/Real.sqrt j) atTop atTop :=
    strictMono_extend_fast (gs ∘ η) (ns ∘ η) (densityBackground l) hgη
      (hfast.comp hη.tendsto_atTop) hbaseFast
  have hD : ∀ᶠ j in atTop, (m j:ℝ) ≤ (M+1)*j := by
    filter_upwards [hm.eventually (eventually_lt_nhds (show l < M+1 by linarith [hl.2])),
      eventually_ge_atTop (1:ℕ)] with j hj hg
    have hp : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
    exact ((div_lt_iff₀ hp).mp hj).le
  have hL := original_supercritical_score_poisson_at_density H T C MI m hmFast (M+1) (by positivity) hD
    (ENNReal.ofReal l) ENNReal.ofReal_ne_top (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm) Q hQ f
  have hF : Tendsto (fun j => A j (m j)) atTop (𝓝 L) := hL
  have hsub : Tendsto (fun j => A (gs (η j)) (ns (η j))) atTop (𝓝 L) := by
    apply (hF.comp hgη.tendsto_atTop).congr'
    exact Eventually.of_forall (fun j =>
      congrArg (A (gs (η j))) (hgη.injective.extend_apply (ns ∘ η) (densityBackground l) j))
  obtain ⟨j,hj⟩ := ((Metric.tendsto_nhds.mp hsub) ε hε).exists
  exact (not_lt_of_ge (huBad (v (w j))).1) hj

include T C MI in
/-- Existence of the genuine PPP limit for the original Section 17
physical scores, prior to the separate score-to-spectrum comparison. -/
theorem original_supercritical_score_poisson (gs ns : ℕ → ℕ)
    (hgs : Tendsto gs atTop atTop)
    (hfast : Tendsto (fun i => (ns i : ℝ)/Real.sqrt (gs i)) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ i in atTop, (ns i : ℝ) ≤ M*(gs i:ℝ)) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun i => wpProbability G (gs i) (ns i))
        (fun _i X => originalSupercriticalScorePoint H X) Q id := by
  obtain ⟨Q,hQ⟩ := poisson_point_process_exists_proved ℝ≥0 quadraticLengthIntensity
  exact ⟨Q,hQ,original_supercritical_score_poisson_bounded_density H T C MI gs ns hgs hfast M hM hDensity Q hQ⟩

end WP.V5.Stage1.SupercriticalPlanarScore
