import Papers.WP.Proof.Analysis.Painleve.ActualFiniteLineContinuation
import Papers.WP.Proof.Analysis.Painleve.PuncturedRegularSection

noncomputable section
namespace WP.Analysis.PainleveLineContinuation
open Set PainleveGerms PainleveGerms.SolutionGerm

/-- A pole at the initial point causes no obstruction: its actual punctured
regular section reaches a regular germ, after which the proved finite-line
continuation applies. The initial pole germ itself is preserved exactly. -/
theorem exists_actual_unit_line_lift_from_any_germ (g : SolutionGerm)
    (d : ℂ) (hd : ‖d‖=1) (L : ℝ) (hL : 0≤L) :
    ∃ Γ : ℝ → SolutionGerm, Γ 0=g ∧ ContinuousOn Γ (Icc 0 L) ∧
      ∀ t∈Icc 0 L, (Γ t).point=g.point+(t : ℂ)*d := by
  rcases eq_or_lt_of_le hL with hzero|hLpos
  · have hL0 : L=0 := hzero.symm
    subst L
    refine ⟨fun _ => g,rfl,continuous_const.continuousOn,?_⟩
    intro t ht
    have ht0 : t=0 := le_antisymm ht.2 ht.1
    simp only [ht0,Complex.ofReal_zero,zero_mul,add_zero]
  · obtain ⟨r,hr,F,hFpoint,hFcenter,hFregular⟩ := exists_punctured_regular_section g
    let ε := min (L/2) (r/2)
    have hε : 0<ε := by dsimp [ε]; positivity
    have hεL : ε≤L := (min_le_left _ _).trans (by linarith)
    have hεr : ε<r := (min_le_right _ _).trans_lt (by linarith)
    let D := totalSection F g
    let Λ : ℝ → SolutionGerm := fun t => D (g.point+(t : ℂ)*d)
    have hDpoint : ∀ z∈Metric.ball g.point r, (D z).point=z := by
      intro z hz
      dsimp only [D]
      rw [totalSection_eq F g hz]
      exact hFpoint _
    have hΛ := actual_disk_forward_lift hd hεr (totalSection_continuousOn F g) hDpoint
    have hΛ₀ : Λ 0=g := by
      dsimp only [Λ,D]
      simp only [Complex.ofReal_zero,zero_mul,add_zero]
      rw [totalSection_eq F g (Metric.mem_ball_self hr)]
      exact hFcenter _
    have hepoint : (Λ ε).point=g.point+(ε : ℂ)*d := hΛ.2 ε ⟨hε.le,le_rfl⟩
    have hball : g.point+(ε : ℂ)*d∈Metric.ball g.point r :=
      disk_forward_line_mapsTo hd hεr ⟨hε.le,le_rfl⟩
    have hne : g.point+(ε : ℂ)*d≠g.point := by
      intro he
      have heq := unit_line_dist g.point hd ε 0
      simp only [Complex.ofReal_zero,zero_mul,add_zero,sub_zero,abs_of_pos hε,he,dist_self] at heq
      linarith
    have hregular : Regular (Λ ε) := by
      dsimp only [Λ,D]
      rw [totalSection_eq F g hball]
      exact hFregular _ hne
    obtain ⟨Γ,hinit,hcont,hbase⟩ := exists_actual_unit_line_lift (Λ ε) hregular d hd
      (L-ε) (sub_nonneg.mpr hεL)
    have hjoin : Λ ε=Γ 0 := hinit.symm
    have hlength : ε+(L-ε)=L := by ring
    refine ⟨appendLineLift ε Λ Γ,?_,?_,?_⟩
    · rw [appendLineLift_left _ _ _ hε.le,hΛ₀]
    · simpa only [hlength] using appendLineLift_continuousOn hΛ.1 hcont hjoin
    · intro t ht
      apply appendLineLift_point (u := L-ε) hΛ.2 _ (by simpa only [hlength] using ht)
      intro u hu
      rw [hbase u hu,hepoint]

/-- Every actual meromorphic PI germ continues along every finite affine line,
with arbitrary complex direction including zero and arbitrary nonnegative
length. This is an existence theorem for actual germs, not a path-lift premise. -/
theorem exists_actual_line_lift (g : SolutionGerm) (d : ℂ) (L : ℝ) (hL : 0≤L) :
    ∃ Γ : ℝ → SolutionGerm, Γ 0=g ∧ ContinuousOn Γ (Icc 0 L) ∧
      ∀ t∈Icc 0 L, (Γ t).point=g.point+(t : ℂ)*d := by
  by_cases hd0 : d=0
  · subst d
    exact ⟨fun _ => g,rfl,continuous_const.continuousOn,by intro t _; simp⟩
  · have hn : 0<‖d‖ := norm_pos_iff.mpr hd0
    have hnc : (‖d‖ : ℂ)≠0 := by exact_mod_cast hn.ne'
    have hdir : ‖d/(‖d‖ : ℂ)‖=1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne']
    obtain ⟨Γ,hinit,hcont,hbase⟩ := exists_actual_unit_line_lift_from_any_germ g
      (d/(‖d‖ : ℂ)) hdir (L*‖d‖) (mul_nonneg hL hn.le)
    have hmap : MapsTo (fun t : ℝ => t*‖d‖) (Icc 0 L) (Icc 0 (L*‖d‖)) := by
      intro t ht
      exact ⟨mul_nonneg ht.1 hn.le,mul_le_mul_of_nonneg_right ht.2 hn.le⟩
    refine ⟨fun t => Γ (t*‖d‖),by simpa only [zero_mul] using hinit,
      hcont.comp (by fun_prop) hmap,?_⟩
    intro t ht
    rw [hbase _ (hmap ht),Complex.ofReal_mul]
    congr 1
    field_simp

/-- The finite-line continuation is instantiated on the actual convergent PI
Cauchy solution for every complex initial location, value and derivative. -/
theorem exists_cauchy_data_line_lift (p a b d : ℂ) (L : ℝ) (hL : 0≤L) :
    ∃ Γ : ℝ → SolutionGerm, Γ 0=finiteData p a b ∧ ContinuousOn Γ (Icc 0 L) ∧
      ∀ t∈Icc 0 L, (Γ t).point=p+(t : ℂ)*d := by
  simpa only [finiteData_point] using exists_actual_line_lift (finiteData p a b) d L hL

/-- Actual Laurent pole data are admitted as starting points, with no removal
or replacement of the initial pole germ. -/
theorem exists_pole_data_line_lift (p a d : ℂ) (L : ℝ) (hL : 0≤L) :
    ∃ Γ : ℝ → SolutionGerm, Γ 0=poleData p a ∧ ContinuousOn Γ (Icc 0 L) ∧
      ∀ t∈Icc 0 L, (Γ t).point=p+(t : ℂ)*d := by
  simpa only [poleData_point] using exists_actual_line_lift (poleData p a) d L hL

end WP.Analysis.PainleveLineContinuation
