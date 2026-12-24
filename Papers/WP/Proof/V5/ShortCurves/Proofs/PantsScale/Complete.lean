import Papers.WP.Proof.V5.ShortCurves.Proofs.PantsScale.ProfileBounds
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsConcentration

noncomputable section
namespace WP.V5.Stage1.ShortPantsScale
open Set Filter
open scoped Topology

lemma count_successor_ratio (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun g : ℕ => ((n g : ℝ)-1)/(n g : ℝ)) atTop (𝓝 1) := by
  have hi := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hn
  have ht := (tendsto_const_nhds (x:=(1 : ℝ))).sub hi
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hn.eventually_ge_atTop 1] with g hg
  have hN : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g ≠ 0 by omega)
  change 1-1/(n g : ℝ) = ((n g : ℝ)-1)/(n g : ℝ)
  field_simp

lemma pantsScale_sparse_identity (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    pantsScale g n/((n : ℝ)^2/(32*Real.pi^2*g)) =
      (((n : ℝ)-1)/(n : ℝ))*((4*Real.pi^2)/profileC ((n : ℝ)/g)) := by
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hC := (Analysis.volume_profile_C_pos ((n : ℝ)/g) (by positivity)).ne'
  unfold pantsScale
  field_simp
  ring

lemma pantsScale_dense_identity (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    pantsScale g n/(xCritical*n/(8*Real.pi^2)) =
      (((n : ℝ)-1)/(n : ℝ))*
        (((Real.pi^2/xCritical)*((n : ℝ)/g))/profileC ((n : ℝ)/g)) := by
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx0 := Analysis.xCritical_pos_parameter.ne'
  have hC := (Analysis.volume_profile_C_pos ((n : ℝ)/g) (by positivity)).ne'
  unfold pantsScale
  field_simp

lemma pantsScale_sparse_endpoint (n : ℕ → ℕ)
    (hnfast : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (hndensity : Tendsto (fun g : ℕ => (n g : ℝ)/g) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => pantsScale g (n g) /
      ((n g : ℝ)^2/(32*Real.pi^2*g))) atTop (𝓝 1) := by
  have hn := RandomGeometry.pants_fast_cusps_tendsto_atTop n hnfast
  have hp := Critical.surviving_profile_C_zero (fun g : ℕ => (n g : ℝ)/g)
    (fun _ => by positivity) hndensity
  have hprof : Tendsto (fun g : ℕ => (4*Real.pi^2)/profileC ((n g : ℝ)/g))
      atTop (𝓝 1) := by
    have hπ : (4*Real.pi^2 : ℝ) ≠ 0 := by positivity
    have hq : Tendsto (fun g : ℕ => (4*Real.pi^2)/profileC ((n g : ℝ)/g))
        atTop (𝓝 ((4*Real.pi^2)/(4*Real.pi^2))) :=
      tendsto_const_nhds.div hp hπ
    rwa [div_self hπ] at hq

  have ht := (count_successor_ratio n hn).mul hprof
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),hn.eventually_ge_atTop 2] with g hg hng
  exact (pantsScale_sparse_identity g (n g) hg hng).symm

lemma pantsScale_dense_endpoint (n : ℕ → ℕ)
    (hndensity : Tendsto (fun g : ℕ => (n g : ℝ)/g) atTop atTop) :
    Tendsto (fun g : ℕ => pantsScale g (n g) /
      (xCritical*n g/(8*Real.pi^2))) atTop (𝓝 1) := by
  have hnR : Tendsto (fun g : ℕ => (n g : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hndensity
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hg)
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.mp hnR
  have hp := (Analysis.profileC_critical_equivalence.comp hndensity).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  simp only [Function.comp_def, inv_div, inv_one] at hp
  have ht := (count_successor_ratio n hn).mul hp
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),hn.eventually_ge_atTop 2] with g hg hng
  exact (pantsScale_dense_identity g (n g) hg hng).symm

/-- Whole original comparison and both density endpoints of the literal q_g. -/
theorem pants_scale_comparison_and_endpoints_proved :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g n : ℕ, 1 ≤ g → 2 ≤ n →
      c*(n : ℝ)^2/((g : ℝ)+n) ≤ pantsScale g n ∧
      pantsScale g n ≤ C*(n : ℝ)^2/((g : ℝ)+n)) ∧
    (∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop →
      Tendsto (fun g : ℕ => (n g : ℝ)/g) atTop (𝓝 0) →
      Tendsto (fun g : ℕ => pantsScale g (n g)/
        ((n g : ℝ)^2/(32*Real.pi^2*g))) atTop (𝓝 1)) ∧
    (∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ)/g) atTop atTop →
      Tendsto (fun g : ℕ => pantsScale g (n g)/
        (xCritical*n g/(8*Real.pi^2))) atTop (𝓝 1)) := by
  exact ⟨pantsScale_uniform_comparison,pantsScale_sparse_endpoint,pantsScale_dense_endpoint⟩

end WP.V5.Stage1.ShortPantsScale
