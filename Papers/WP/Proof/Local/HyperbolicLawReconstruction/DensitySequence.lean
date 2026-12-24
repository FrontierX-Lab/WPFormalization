import Papers.WP.Proof.Local.Targets.LocalFamilyTargets
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.HyperbolicLaw
open WP.External WP.V5.Local.Statements

/-- A genuine stable positive-mass WP sequence at ANY finite nonnegative
cusp density. It makes the original universal convergence predicates
nonvacuous without a new source or statistical assumption. -/
theorem exists_positive_wp_density_sequence (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (g n : ℕ → ℕ) (_hs : ∀ k, WP.Stable (g k) (n k)),
      (∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0) ∧
      Tendsto g atTop atTop ∧
      Tendsto (fun k => cuspDensity (g k) (n k)) atTop (𝓝 lam) := by
  let g : ℕ → ℕ := fun k => k+2
  let n : ℕ → ℕ := fun k => ⌊lam*((k+2 : ℕ) : ℝ)⌋₊+1
  have hs : ∀ k, WP.Stable (g k) (n k) := by
    intro k
    change 2 < 2*(k+2)+n k
    omega
  refine ⟨g,n,hs,?_,tendsto_add_atTop_nat 2,?_⟩
  · intro k hz
    have hp := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G (g k) (n k) (hs k)
      (by dsimp [n];omega)
    simp only [cuspVolume,wpVolume,hz,ENNReal.toReal_zero,lt_self_iff_false] at hp
  · have ht : Tendsto (fun k : ℕ => ((k+2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hf := (tendsto_nat_floor_mul_div_atTop hlam).comp ht
    have hi := tendsto_inv_atTop_zero.comp ht
    convert hf.add hi using 1 <;> simp [cuspDensity,g,n,Nat.cast_add,add_div,one_div]

end WP.V5.Local.HyperbolicLaw
