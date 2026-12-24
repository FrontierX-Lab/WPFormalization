import Papers.WP.Proof.Critical.PantsTrimming.Bounds

/-! The source's expected small-waist bound, exported as a mean rather than
substituted by the weaker probability conclusion. No new moment premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.ModelCountUI
open Set MeasureTheory Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.PantsTrimming
open scoped ENNReal _root_.Topology
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

theorem original_small_waist_expected_quadratic (MI : MirzakhaniIntegration G H T)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ,0 < C ∧ ∀n : ℕ→ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∀d : ℝ,0 ≤ d → d ≤ 1 → ∀ᶠg in atTop,
        (∫⁻X : G.Moduli g (n g) (fun _ => 0),(H.pantsCount X d:ℝ≥0∞)
          ∂wpProbability G g (n g)) ≤ ENNReal.ofReal (C*d^2) := by
  let C := c^2/(8*Real.pi^2)*Real.exp (1/2:ℝ)+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n hn d hd hd1
  by_cases hdz : d=0
  · subst d
    filter_upwards [] with g
    simp only [pantsCount_zero (H:=H),Nat.cast_zero,lintegral_zero,zero_pow two_ne_zero,
      mul_zero,ENNReal.ofReal_zero,le_refl]
  · have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hdz)
    have hMass : mass c d < C*d^2 := by
      have h := mass_quadratic_bound c d hd hd1
      have hp := sq_pos_of_pos hdp
      dsimp only [C]
      nlinarith
    have hPos : 0 < C*d^2 := mul_pos hC (sq_pos_of_pos hdp)
    have ht : ENNReal.ofReal (mass c d) < ENNReal.ofReal (C*d^2) :=
      (ENNReal.ofReal_lt_ofReal_iff hPos).mpr hMass
    exact ((pantsCount_mean_tendsto T MI n c hc hn d hd).eventually (gt_mem_nhds ht)).mono
      (fun _ h => h.le)
end WP.V5.Stage1.ModelCountUI
