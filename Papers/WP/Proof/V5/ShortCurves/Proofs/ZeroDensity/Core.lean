import Papers.WP.Proof.Volumes.AllCuspRatios
import Papers.WP.Proof.Geometry.Bridge

/-! The uniform actual zero-density cusp-ratio input follows from the
independent cusp component and its P-free zero-density profile. No combined
G1 theorem, positive-density hypothesis, or increasing cusp count is used. -/

noncomputable section
universe u v
namespace WP.V5.Stage1.ShortZeroDensity
open Set Filter MeasureTheory WP.External
open scoped Topology

lemma profileC_relative_origin_bound (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    |profileC l/(4*Real.pi^2)-1| ≤ 2*l := by
  have hC := Analysis.volume_profile_C_pos l hl
  have hπ : 0 < (4*Real.pi^2 : ℝ) := by positivity
  have hb := Analysis.volume_profile_C_log_comparison l 0 hl le_rfl
  have hlog : |Real.log (profileC l/(4*Real.pi^2))| ≤ l := by
    rw [Real.log_div hC.ne' hπ.ne']
    simpa only [profileC_zero_volume_ratios, sub_zero, abs_of_nonneg hl,
      min_eq_right hl, add_zero, div_one] using hb
  calc
    _ = |Real.exp (Real.log (profileC l/(4*Real.pi^2)))-1| := by
      rw [Real.exp_log (div_pos hC hπ)]
    _ ≤ 2*|Real.log (profileC l/(4*Real.pi^2))| :=
      Real.abs_exp_sub_one_le (hlog.trans hl1)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by norm_num)

lemma numerical_uniform_cusp_error (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g : ℕ, G ≤ g →
      ∀ N : ℕ, (N : ℝ)/g ≤ 1 → ∀ j : ℕ, j ≤ N →
        |volumeModel P g (j+1)/(8*Real.pi^2*g*volumeModel P g j)-1| ≤
          3*C/g+2*((N : ℝ)/g) := by
  obtain ⟨C,hC,G,hbound⟩ := volume_ratios_cusp_all_independent P
  refine ⟨C,hC,G+2,?_⟩
  intro g hg N hN j hj
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hlj : 0 ≤ (j : ℝ)/g := by positivity
  have hle : (j : ℝ)/g ≤ (N : ℝ)/g :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) hgR.le
  let a : ℝ := (volumeModel P g (j+1)/(2*g*volumeModel P g j))/profileC ((j : ℝ)/g)
  let b : ℝ := profileC ((j : ℝ)/g)/(4*Real.pi^2)
  have ha : |a-1| ≤ C/(g : ℝ) := hbound g (by omega) j
  have hb : |b-1| ≤ 2*((N : ℝ)/g) :=
    (profileC_relative_origin_bound _ hlj (hle.trans hN)).trans
      (mul_le_mul_of_nonneg_left hle (by norm_num))
  have hb3 : |b| ≤ 3 := by
    have hh := abs_add_le (b-1) 1
    rw [sub_add_cancel, abs_one] at hh
    linarith
  have heq : volumeModel P g (j+1)/(8*Real.pi^2*g*volumeModel P g j) = a*b := by
    dsimp [a,b]
    rw [div_mul_div_cancel₀ (Analysis.volume_profile_C_pos _ hlj).ne', div_div]
    congr 1
    ring
  rw [heq, show a*b-1 = (a-1)*b+(b-1) by ring]
  calc
    _ ≤ |(a-1)*b|+|b-1| := abs_add_le _ _
    _ = |a-1| * |b| + |b-1| := by rw [abs_mul]
    _ ≤ (C/(g : ℝ))*3+2*((N : ℝ)/g) := add_le_add
      (mul_le_mul ha hb3 (abs_nonneg _) (by positivity)) hb
    _ = _ := by ring

/-- Whole original MZ zero-density input on the original supplied G,
uniform over the full interval 0<=j<=n(g), without n(g)->infinity. -/
theorem mz_zero_density_uniform_cusp_ratio_proved
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/g) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop, ∀ j : ℕ, j ≤ n g →
      |cuspVolume G g (j+1)/(8*Real.pi^2*g*cuspVolume G g j)-1| ≤ ε := by
  obtain ⟨C,hC,G₀,hbound⟩ := numerical_uniform_cusp_error P
  have he : Tendsto (fun g : ℕ => 3*C/(g : ℝ)+2*((n g : ℝ)/g)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (3*C)).add (hn.const_mul 2)
  intro ε hε
  filter_upwards [eventually_ge_atTop (G₀+2),
    hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    he.eventually (gt_mem_nhds hε)] with g hg hsmall herr
  intro j hj
  have hs (k : ℕ) : Stable g k := by unfold Stable; omega
  rw [Geometry.cuspVolume_eq_volumeModel P G g (j+1) (hs _),
    Geometry.cuspVolume_eq_volumeModel P G g j (hs _)]
  exact (hbound g (by omega) (n g) hsmall.le j hj).trans herr.le

end WP.V5.Stage1.ShortZeroDensity
