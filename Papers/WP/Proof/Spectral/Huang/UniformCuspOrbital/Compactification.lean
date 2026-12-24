import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open scoped Topology
namespace WP.V5.Spectral.CuspUniform
open Set Filter

/-- Compactification by g/n turns sequential finite-density and dense bounds
into a joint bound for all large genus and n/g bounded below. The two sequential
premises are internal reduction hypotheses, to be discharged by actual orbital L1. -/
theorem uniform_of_two_regimes (E : ℕ → ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hfinite : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      ∀ lam : ℝ, 0 < lam →
        Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam) →
        ∃ C : ℝ, ∀ᶠ i in atTop, E (gs i) (ns i) ≤ C)
    (hdense : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto ns atTop atTop →
      Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) →
        ∃ C : ℝ, ∀ᶠ i in atTop, E (gs i) (ns i) ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g : ℕ, N ≤ g → ∀ n : ℕ, a * (g : ℝ) ≤ (n : ℝ) → E g n ≤ C := by
  by_contra! h
  have hbad (j : ℕ) : ∃ g : ℕ, j + 3 ≤ g ∧ ∃ n : ℕ,
      a * (g : ℝ) ≤ (n : ℝ) ∧ (j : ℝ) + 1 < E g n := by
    exact h ((j : ℝ) + 1) (by positivity) (j + 3) (by omega)
  choose gs hgs ns hns hE using hbad
  have hg : Tendsto gs atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    have hgj := hgs j
    exact hj.trans (by omega)
  have hgp (j : ℕ) : 0 < (gs j : ℝ) := by
    exact_mod_cast (show 0 < gs j by have := hgs j; omega)
  have hnp (j : ℕ) : 0 < (ns j : ℝ) := (mul_pos ha (hgp j)).trans_le (hns j)
  have hnreal : Tendsto (fun j => (ns j : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono hns
    exact (tendsto_natCast_atTop_atTop.comp hg).const_mul_atTop ha
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hnreal.eventually_ge_atTop (N : ℝ)] with j hj
    exact_mod_cast hj
  have hratio (j : ℕ) : (gs j : ℝ) / (ns j : ℝ) ∈ Icc 0 (1 / a) := by
    refine ⟨div_nonneg (hgp j).le (hnp j).le, ?_⟩
    apply (div_le_div_iff₀ (hnp j) ha).mpr
    simpa only [one_mul, mul_one, mul_comm] using hns j
  obtain ⟨r, hr, phi, hphi, hlim⟩ := isCompact_Icc.tendsto_subseq hratio
  have hphitop := hphi.tendsto_atTop
  have hbounded : ∃ C : ℝ, ∀ᶠ j in atTop, E (gs (phi j)) (ns (phi j)) ≤ C := by
    by_cases hr0 : r = 0
    · rw [hr0] at hlim
      exact hdense (gs ∘ phi) (ns ∘ phi) (hg.comp hphitop) (hn.comp hphitop) hlim
    · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hinv := hlim.inv₀ hr0
      have hdiv : Tendsto (fun j => ((ns ∘ phi) j : ℝ) / ((gs ∘ phi) j : ℝ))
          atTop (𝓝 r⁻¹) := by
        simpa only [Function.comp_def, inv_div] using hinv
      exact hfinite (gs ∘ phi) (ns ∘ phi) (hg.comp hphitop) r⁻¹ (inv_pos.mpr hrp) hdiv
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨K, hK⟩ := exists_nat_gt C
  obtain ⟨j, hj, hjK⟩ := (hC.and (hphitop.eventually_ge_atTop K)).exists
  have hkj : (K : ℝ) ≤ (phi j : ℝ) := by exact_mod_cast hjK
  have hb := hE (phi j)
  linarith

/-- The same argument also proves eventual joint integrability (or any other
property), when every density regime supplies it. A failed property is detected
by the actual genus, so an undefined Bochner integral cannot fake the bound. -/
theorem uniform_property_and_bound (E : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop)
    (a : ℝ) (ha : 0 < a)
    (hfinite : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      ∀ lam : ℝ, 0 < lam →
        Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam) →
        ∃ C : ℝ, ∀ᶠ i in atTop, P (gs i) (ns i) ∧ E (gs i) (ns i) ≤ C)
    (hdense : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto ns atTop atTop →
      Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) →
        ∃ C : ℝ, ∀ᶠ i in atTop, P (gs i) (ns i) ∧ E (gs i) (ns i) ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g : ℕ, N ≤ g → ∀ n : ℕ, a * (g : ℝ) ≤ (n : ℝ) → P g n ∧ E g n ≤ C := by
  classical
  let E' : ℕ → ℕ → ℝ := fun g n => if P g n then E g n else (g : ℝ)
  have hf : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      ∀ lam : ℝ, 0 < lam →
        Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam) →
        ∃ C : ℝ, ∀ᶠ i in atTop, E' (gs i) (ns i) ≤ C := by
    intro gs ns hg lam hlam hd
    obtain ⟨C, hC⟩ := hfinite gs ns hg lam hlam hd
    refine ⟨C, hC.mono ?_⟩
    intro i hi
    simpa only [E', ite_eq_left hi.1] using hi.2
  have hd : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto ns atTop atTop →
      Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) →
        ∃ C : ℝ, ∀ᶠ i in atTop, E' (gs i) (ns i) ≤ C := by
    intro gs ns hg hn hr
    obtain ⟨C, hC⟩ := hdense gs ns hg hn hr
    refine ⟨C, hC.mono ?_⟩
    intro i hi
    simpa only [E', ite_eq_left hi.1] using hi.2
  obtain ⟨C, hC, N, hN, hB⟩ := uniform_of_two_regimes E' a ha hf hd
  obtain ⟨K, hK⟩ := exists_nat_gt C
  refine ⟨C, hC, max N K, hN.trans (le_max_left _ _), ?_⟩
  intro g hg n hn
  have hb := hB g ((le_max_left _ _).trans hg) n hn
  have hp : P g n := by
    by_contra hp
    have hgc : (g : ℝ) ≤ C := by simpa only [E', ite_eq_right hp] using hb
    have hkg : (K : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast (le_max_right N K).trans hg
    linarith
  exact ⟨hp, by simpa only [E', ite_eq_left hp] using hb⟩

end WP.V5.Spectral.CuspUniform
