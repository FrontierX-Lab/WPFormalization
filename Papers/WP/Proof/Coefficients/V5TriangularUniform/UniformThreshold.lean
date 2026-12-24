import Papers.WP.Proof.Coefficients.V5TriangularUniform.ArrayLimit

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows
open scoped Topology

/-- The original uniform threshold, before every PMF, scale and central integer. -/
theorem triangular_local_limit_uniform_proof (c C : ℝ) (hc : 0<c) (hC : 0<C) :
    ∀ ε : ℝ, 0<ε → ∃ M : ℝ, 0<M ∧
      ∀ h : ℕ, 1≤h → ∀ p : PMF ℕ, ∀ z : ℝ,
        TriangularHypotheses p z c C → M ≤ (h : ℝ)*z →
        ∀ m : ℕ, |(m : ℝ)-(h : ℝ)*lawMean p| ≤ 1 →
          |Real.sqrt (2*Real.pi*(h : ℝ)*lawVariance p)*iidSumMass p h m-1| ≤ ε := by
  intro ε hε
  by_contra hno
  push Not at hno
  have hbad (j : ℕ) : ∃ h : ℕ, 1≤h ∧ ∃ p : PMF ℕ, ∃ z : ℝ,
      TriangularHypotheses p z c C ∧ (j:ℝ)+1≤(h:ℝ)*z ∧ ∃ m : ℕ,
      |(m:ℝ)-(h:ℝ)*lawMean p|≤1 ∧
      ε < |Real.sqrt (2*Real.pi*(h:ℝ)*lawVariance p)*iidSumMass p h m-1| := by
    exact hno ((j:ℝ)+1) (by positivity)
  choose hs hh ps zs hsource hlarge ms hcenter herror using hbad
  have hscale : Tendsto (fun j : ℕ => (hs j:ℝ)*zs j) atTop atTop := by
    apply tendsto_atTop_mono' atTop (Eventually.of_forall hlarge)
    exact tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)
  have hlimit := array_local_limit ps hs ms zs c C hc hC hh hsource hcenter hscale
  have habs : Tendsto (fun j : ℕ =>
      |Real.sqrt (2*Real.pi*(hs j:ℝ)*lawVariance (ps j))*iidSumMass (ps j) (hs j) (ms j)-1|)
      atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,abs_zero] using (hlimit.sub_const 1).abs
  obtain ⟨j,hj⟩ := (habs.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge hj.le) (herror j)

end WP.V5.CoefficientsVolume.TriangularUniform
