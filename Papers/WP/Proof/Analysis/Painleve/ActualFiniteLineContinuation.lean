import Papers.WP.Proof.Analysis.Painleve.ActualThresholdExtension
import Papers.WP.Proof.Analysis.Painleve.AppendActualThresholdDisk
import Papers.WP.Proof.Analysis.Painleve.UniformThresholdScale

noncomputable section
namespace WP.Analysis.PainleveLineContinuation
open Set PainleveGerms PainleveGerms.SolutionGerm

/-- Every regular actual PI germ admits an actual continuous meromorphic-germ
continuation along every finite unit-speed line. Threshold hits, all returning
disks and the common energy estimate are actually constructed; positive
center spacing rules out an infinite sequence of unfinished stages. -/
theorem exists_actual_unit_line_lift (g : SolutionGerm) (hg : Regular g)
    (d : ℂ) (hd : ‖d‖=1) (L : ℝ) (hL : 0≤L) :
    ∃ Γ : ℝ → SolutionGerm, Γ 0=g ∧ ContinuousOn Γ (Icc 0 L) ∧
      ∀ t∈Icc 0 L, (Γ t).point=g.point+(t : ℂ)*d := by
  obtain ⟨ρ,hρ,hmargin⟩ := exists_initial_threshold_distance g hg
  obtain ⟨s₀,hs₀,hdisks⟩ := exists_uniform_germ_disk_of_path_energy
    (‖g.point‖+L) ‖energyValue g‖ (Real.pi*L) (by positivity) (norm_nonneg _) (by positivity)
  obtain ⟨s,hs,hsmall,hρs,hlarge⟩ := exists_uniform_threshold_scale hs₀ hρ (norm_nonneg (value g))
  have hvalue : ‖value g‖<(s^2)⁻¹ := by linarith
  by_contra hno
  have stages : ∀ n : ℕ, Nonempty (FiniteStage g d L s n) := by
    intro n
    induction n with
    | zero => exact ⟨initialStage g d L s hg hvalue⟩
    | succ n ih =>
      obtain ⟨S⟩ := ih
      have hbefore : S.endpoint<L := by
        by_contra hnot
        exact hno (S.line_lift_of_reached (le_of_not_gt hnot))
      obtain ⟨x,hx,Γ,hinit,hcont,hbase,hkeep,hnew,hcase,henergy⟩ := S.extend_to_threshold hs hd hbefore
      have hx0 : 0≤x := S.endpoint_nonneg.trans hx.1.le
      have hxmem : x∈Icc (0 : ℝ) x := ⟨hx0,le_rfl⟩
      have hhit : ‖value (Γ x)‖=(s^2)⁻¹ := by
        rcases hcase with hgoal|hhit
        · subst x
          exact False.elim (hno ⟨Γ,hinit,hcont,hbase⟩)
        · exact hhit
      have hρx : ρ≤x := hmargin d x Γ hd hx0 hcont hinit hbase (by rw [hhit]; exact hlarge)
      have hcx : (Γ x).point=g.point+(x : ℂ)*d := hbase x hxmem
      have hcxbound : ‖(Γ x).point‖≤‖g.point‖+L := by
        rw [hcx]
        exact unit_line_norm_le _ hd hx0 hx.2
      have hex := hdisks s hs hsmall (Γ x) (hnew x ⟨hx.1.le,le_rfl⟩).1 hcxbound hhit
        (by change ‖energyValue (Γ x)‖≤_; rw [hhit]; exact henergy)
      rw [hcx] at hex
      obtain ⟨F,hFpoint,hFcenter,hFcircle⟩ := hex
      let D := totalSection F (Γ x)
      have hDcont : ContinuousOn D (Metric.ball (g.point+(x : ℂ)*d) (4*s)) :=
        totalSection_continuousOn F (Γ x)
      have hDpoint : ∀ z∈Metric.ball (g.point+(x : ℂ)*d) (4*s), (D z).point=z := by
        intro z hz
        dsimp only [D]
        rw [totalSection_eq F (Γ x) hz]
        exact hFpoint _
      have hDanchor : Γ x=D (g.point+(x : ℂ)*d) := by
        dsimp only [D]
        rw [totalSection_eq F (Γ x) (Metric.mem_ball_self (by positivity : 0<4*s))]
        exact (hFcenter _).symm
      have hDcircle : ∀ z, dist z (g.point+(x : ℂ)*d)=3*s →
          Regular (D z) ∧ ‖value (D z)‖<(s^2)⁻¹ := by
        intro z hz
        have hzball : z∈Metric.ball (g.point+(x : ℂ)*d) (4*s) := by
          rw [Metric.mem_ball,hz]
          linarith
        dsimp only [D]
        rw [totalSection_eq F (Γ x) hzball]
        exact hFcircle _ hz
      exact S.append_actual_disk hs hd hx.1 hx.2 (hρs.trans hρx)
        Γ hinit hcont hbase hkeep hnew D hDcont hDpoint hDanchor hDcircle
  obtain ⟨N,hN⟩ := exists_nat_gt (L/(3*s))
  obtain ⟨S⟩ := stages N
  have hbound := S.count_bound hL
  have hbig : L<(N : ℝ)*(3*s) := (div_lt_iff₀ (by positivity : 0<3*s)).mp hN
  linarith

end WP.Analysis.PainleveLineContinuation
