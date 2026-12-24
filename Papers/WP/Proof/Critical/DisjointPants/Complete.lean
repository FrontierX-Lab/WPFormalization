import Papers.WP.Proof.Critical.DisjointPants.ZeroIntensity

/-! Fixed compact physical-waist factorial densities for actual ordered
DISJOINT pants. Overlapping tuples and metric-neighborhood failures are not
removed by this statement; no full point-process limit is asserted here. -/
noncomputable section
set_option maxHeartbeats 0
set_option linter.style.haveILetI false
universe u v w z
namespace WP.V5.Critical.DisjointPants
open WP.External MeasureTheory Filter
open scoped ENNReal Topology
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- The exact fixed-window ordered disjoint pants moment limit, including
zero intensity, bounded cusp sequences, empty tuples and empty windows. -/
theorem all_critical_ordered_disjoint_moments (n : ℕ→ℕ) (c : ℝ) (hc : 0≤c)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (r : ℕ) (I : Fin r→Set ℝ) (hI : ∀i,MeasurableSet (I i))
    (L : ℝ) (hL : 0≤L) (hIL : ∀i,I i⊆Set.Icc 0 L) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      (windowCount T X L I : ℝ≥0∞) ∂wpProbability G g (n g)) atTop
      (𝓝 (ENNReal.ofReal (∏i,∫s in I i,c^2/(8*Real.pi^2)*Real.sinh (s/2)))) := by
  by_cases hc0 : c=0
  · subst c
    by_cases hr : r=0
    · subst r
      simp only [Fin.prod_univ_zero,ENNReal.ofReal_one]
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1)).congr'
      filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
      letI : IsProbabilityMeasure (wpProbability G g (n g)) := probability_all_cusps G g (n g) hg
      simp only [windowCount_zero T,Nat.cast_one,lintegral_one,measure_univ]
    · have hp : (∏i : Fin r,∫s in I i,(0:ℝ)^2/(8*Real.pi^2)*Real.sinh (s/2))=0 := by
        simp [hr]
      rw [hp,ENNReal.ofReal_zero]
      exact ordered_disjoint_moments_zero T MI n hn r (by omega) I hI L hIL
  · exact ordered_disjoint_moments_tendsto T MI n c (lt_of_le_of_ne hc (Ne.symm hc0))
      hn r I hI L hL hIL

end WP.V5.Critical.DisjointPants
