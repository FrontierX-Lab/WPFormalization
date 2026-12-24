import Papers.WP.Proof.HigherOrder.V5SlitGreenHarmonic
import Papers.WP.Proof.External.V5HarmonicMaximum

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter InnerProductSpace
open WP.V5.Task2.HigherOrder.Repr2
open scoped Topology

lemma real_slit_isClosed (T : ℝ) : IsClosed (realSlit T) :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re.abs continuous_const)

/-- The paper's comparison is proved using only the generic classical weak
maximum principle; the actual Green function and every finite bound are proved. -/
lemma slit_dirichlet_green_comparison (R M : ℝ) (hM : 0 < M)
    (hOuter : ∀ z : ℂ,‖z‖=R → M ≤ slitGreen z)
    (ω : ℂ → ℝ) (hω : SlitDirichletWeight R 1 ω) :
    ∀ z : ℂ,‖z‖ ≤ R → 1-slitGreen z/M ≤ ω z := by
  have hD : IsOpen (slitDisk R 1) := Metric.isOpen_ball.sdiff (real_slit_isClosed 1)
  have hclosure : closure (slitDisk R 1) ⊆ Metric.closedBall (0:ℂ) R :=
    closure_minimal (fun z hz=>Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz.1).le)) Metric.isClosed_closedBall
  let u : ℂ → ℝ := fun z=>1-slitGreen z/M-ω z
  have hu : HarmonicOnNhd u (slitDisk R 1) := by
    intro z hz
    have hG := (slit_green_harmonic z hz.2).const_smul (c:=M⁻¹)
    have hH := ((harmonicAt_const (1:ℝ)).sub hG).sub (hω.2.1 z hz)
    have he : u=((fun _:ℂ=>(1:ℝ))-M⁻¹ • slitGreen-ω) := by
      funext t
      simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact hH
  have hc : ContinuousOn u (closure (slitDisk R 1)) :=
    (continuousOn_const.sub (slit_green_continuous.continuousOn.div_const M)).sub (hω.1.mono hclosure)
  have hb : ∀ z ∈ frontier (slitDisk R 1),u z ≤ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hclosure (frontier_subset_closure hz)
    by_cases hs : z ∈ realSlit 1
    · dsimp only [u]
      rw [slit_green_zero_on_slit z hs,hω.2.2.1 z hs]
      norm_num
    · have hznot : z ∉ slitDisk R 1 := by
        rw [hD.frontier_eq] at hz
        exact hz.2
      have hn : ¬‖z‖ < R := by
        intro hlt
        exact hznot ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hlt,hs⟩
      have he : ‖z‖=R := le_antisymm hzR (not_lt.mp hn)
      have hg : 1 ≤ slitGreen z/M := (le_div_iff₀ hM).mpr (by simpa only [one_mul] using hOuter z he)
      dsimp only [u]
      rw [hω.2.2.2 z he]
      linarith only [hg]
  have hmax := WP.External.V5Classical.harmonic_weak_maximum (slitDisk R 1) u 0 hD
    (Metric.isBounded_ball.subset (fun _ hz=>hz.1)) hu hc hb
  intro z hz
  by_cases hs : z ∈ realSlit 1
  · rw [slit_green_zero_on_slit z hs,hω.2.2.1 z hs]
    norm_num
  · by_cases he : ‖z‖=R
    · rw [hω.2.2.2 z he]
      have hg : 1 ≤ slitGreen z/M := (le_div_iff₀ hM).mpr (by simpa only [one_mul] using hOuter z he)
      linarith only [hg]
    · have ht := hmax z ⟨by simpa only [Metric.mem_ball,dist_zero_right] using lt_of_le_of_ne hz he,hs⟩
      dsimp only [u] at ht
      linarith only [ht]

end WP.HigherOrder.V5
