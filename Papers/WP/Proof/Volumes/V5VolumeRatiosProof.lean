import Papers.WP.Proof.Volumes.VolumeRatiosGenus
import Papers.WP.Proof.Volumes.AllCuspRatios
import Papers.WP.Proof.Volumes.VolumeRatiosAlgebra
import Papers.WP.Proof.Analysis.CriticalParameterAsymptotics

/-! Both original v5 ratio statements, using independent proved v3 components.
The weak-limit proof never invokes the combined strong v5 statement. The
actual volume expressions are written out to avoid an import cycle through
NumericalStatements, where the public ratio abbreviations are defined. -/
noncomputable section
namespace WP.V5.Stage1.VolumeRatios
open WP Filter
open scoped Topology

/-- The third ratio uses the independent cusp producer and the proved adjacent
profile estimate, not the combined volume-ratio theorem. -/
lemma third_component_rate (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ, 1 ≤ n →
      |volumeModel P g n^2/(volumeModel P g (n-1)*volumeModel P g (n+1))-1| ≤ C/g :=
  volume_ratios_third_of_cusp_control P (volume_ratios_cusp_all_independent P)
    Analysis.volume_profile_C_adjacent_uniform

/-- A single strict genus threshold controls every cusp count in all three
weak limits. This proof uses only the separate independent component rates. -/
theorem volume_ratio_limits_proved (P : PsiTheory) :
    ∀ ε : ℝ, 0 < ε → ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ n : ℕ,
        |(volumeModel P g n/volumeModel P (g-1) (n+2))/profileB ((n:ℝ)/g)-1| < ε ∧
        |(volumeModel P g (n+1)/(2*(g:ℝ)*volumeModel P g n))/profileC ((n:ℝ)/g)-1| < ε) ∧
      (∀ n : ℕ, 1 ≤ n →
        |volumeModel P g n^2/(volumeModel P g (n-1)*volumeModel P g (n+1))-1| < ε) := by
  obtain ⟨B,hB,GB,hb⟩ := volume_ratios_genus_all_cusps P
  obtain ⟨C,hC,GC,hc⟩ := volume_ratios_cusp_all_independent P
  obtain ⟨D,hD,GD,hd⟩ := third_component_rate P
  intro ε hε
  let A : ℝ := B+C+D
  have hzero : Tendsto (fun g : ℕ => A/(g:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop)).const_mul A
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds hε))
  refine ⟨max 2 (max (max GB GC) (max GD K)),le_max_left _ _,?_⟩
  intro g hg
  have hsmall : A/(g:ℝ) < ε := hK g (by omega)
  have hBA : B ≤ A := by dsimp [A]; linarith
  have hCA : C ≤ A := by dsimp [A]; linarith
  have hDA : D ≤ A := by dsimp [A]; linarith
  constructor
  · intro n
    constructor
    · exact (hb g (by omega) n).trans_lt
        ((div_le_div_of_nonneg_right hBA (by positivity)).trans_lt hsmall)
    · exact (hc g (by omega) n).trans_lt
        ((div_le_div_of_nonneg_right hCA (by positivity)).trans_lt hsmall)
  · intro n hn
    exact (hd g (by omega) n hn).trans_lt
      ((div_le_div_of_nonneg_right hDA (by positivity)).trans_lt hsmall)

/-- The three uniform rates assembled from their independent producers. -/
lemma all_component_rates (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ n : ℕ,
        |(volumeModel P g n/volumeModel P (g-1) (n+2))/profileB ((n:ℝ)/g)-1| ≤ C/(g:ℝ) ∧
        |(volumeModel P g (n+1)/(2*(g:ℝ)*volumeModel P g n))/profileC ((n:ℝ)/g)-1| ≤ C/(g:ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        |volumeModel P g n^2/(volumeModel P g (n-1)*volumeModel P g (n+1))-1| ≤ C/(g:ℝ)) := by
  obtain ⟨C,hC,G,hall⟩ := volume_ratios_join P (volume_ratios_genus_all_cusps P)
    (volume_ratios_cusp_all_independent P) (third_component_rate P)
  exact ⟨C,hC,max 2 G,le_max_left _ _,fun g hg => hall g (by omega)⟩

/-- Pure limit calculus: an inverse-genus error vanishes along every genus
sequence tending to infinity. There is no restriction on any cusp sequence. -/
lemma relative_tendsto_one (gs : ℕ → ℕ) (f : ℕ → ℝ)
    (hgs : Tendsto gs atTop atTop) (C : ℝ) (G : ℕ)
    (herr : ∀ m : ℕ, G ≤ gs m → |f m-1| ≤ C/(gs m:ℝ)) :
    Tendsto f atTop (𝓝 1) := by
  have hzero : Tendsto (fun m : ℕ => C/(gs m:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop).comp hgs)).const_mul C
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((hgs.eventually (eventually_ge_atTop G)).and (hzero.eventually (gt_mem_nhds hε)))
  refine ⟨M,?_⟩
  intro m hm
  simpa only [Real.dist_eq] using
    (herr m (hM m hm).1).trans_lt (hM m hm).2

/-- The complete rate plus both source-normalized high-density equivalents. -/
theorem volume_ratios_complete_proved (P : PsiTheory) :
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ n : ℕ,
        |(volumeModel P g n/volumeModel P (g-1) (n+2))/profileB ((n:ℝ)/g)-1| ≤ C/(g:ℝ) ∧
        |(volumeModel P g (n+1)/(2*(g:ℝ)*volumeModel P g n))/profileC ((n:ℝ)/g)-1| ≤ C/(g:ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        |volumeModel P g n^2/(volumeModel P g (n-1)*volumeModel P g (n+1))-1| ≤ C/(g:ℝ))) ∧
    (∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop →
      Tendsto (fun m => (volumeModel P (gs m) (ns m)/volumeModel P (gs m-1) (ns m+2))/
        (Real.pi^2/(3*Real.sqrt 5*(2*Real.sqrt y₀))*Real.sqrt ((ns m:ℝ)/(gs m:ℝ))))
          atTop (𝓝 1) ∧
      Tendsto (fun m => (volumeModel P (gs m) (ns m+1)/
        (2*(gs m:ℝ)*volumeModel P (gs m) (ns m)))/
        (Real.pi^2/xCritical*((ns m:ℝ)/(gs m:ℝ)))) atTop (𝓝 1)) := by
  refine ⟨all_component_rates P,?_⟩
  intro gs ns hgs hDensity
  obtain ⟨B,_hB,GB,hb⟩ := volume_ratios_genus_all_cusps P
  obtain ⟨C,_hC,GC,hc⟩ := volume_ratios_cusp_all_independent P
  have hB := relative_tendsto_one gs
    (fun m => (volumeModel P (gs m) (ns m)/volumeModel P (gs m-1) (ns m+2))/
      profileB ((ns m:ℝ)/(gs m:ℝ))) hgs B GB (fun m hm => hb (gs m) hm (ns m))
  have hC := relative_tendsto_one gs
    (fun m => (volumeModel P (gs m) (ns m+1)/(2*(gs m:ℝ)*volumeModel P (gs m) (ns m)))/
      profileC ((ns m:ℝ)/(gs m:ℝ))) hgs C GC (fun m hm => hc (gs m) hm (ns m))
  constructor
  · have ht := hB.mul (Analysis.profileB_critical_equivalence.comp hDensity)
    simp only [one_mul] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro m
    exact div_mul_div_cancel₀ (Analysis.volume_profile_B_pos _ (by positivity)).ne'
  · have ht := hC.mul (Analysis.profileC_critical_equivalence.comp hDensity)
    simp only [one_mul] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro m
    exact div_mul_div_cancel₀ (Analysis.volume_profile_C_pos _ (by positivity)).ne'

end WP.V5.Stage1.VolumeRatios
