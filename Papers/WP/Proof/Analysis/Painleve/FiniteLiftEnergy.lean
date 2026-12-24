import Papers.WP.Proof.Analysis.Painleve.GermPathEnergy
import Mathlib.Topology.MetricSpace.Pseudo.Basic

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set

/-- A finite chain of actual regular lifted path pieces has the energy bound
obtained by summing its actual speed costs. Endpoint compatibility is equality
of actual solution germs, not merely equality of their base points or values. -/
theorem finite_regular_pieces_energy_bound (Γ : ℕ → ℝ → SolutionGerm) (d : ℕ → ℝ → ℂ)
    (n : ℕ) (A : ℝ) (D : ℕ → ℝ)
    (hΓ : ∀ i<n, ContinuousOn (Γ i) (Icc 0 1))
    (hreg : ∀ i<n, ∀ t∈Icc (0 : ℝ) 1, Regular (Γ i t))
    (hbase : ∀ i<n, ∀ t∈Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (Γ i s).point) (d i t) (Icc 0 1) t)
    (hvalue : ∀ i<n, ∀ t∈Icc (0 : ℝ) 1, ‖value (Γ i t)‖≤A)
    (hspeed : ∀ i<n, ∀ t∈Icc (0 : ℝ) 1, ‖d i t‖≤D i)
    (hjoin : ∀ i<n, Γ i 1=Γ (i+1) 0) :
    ‖energyValue (Γ n 0)-energyValue (Γ 0 0)‖≤12*A*∑ i∈Finset.range n, D i := by
  have hstep : ∀ i<n, dist (energyValue (Γ i 0)) (energyValue (Γ (i+1) 0))≤12*A*D i := by
    intro i hi
    have he := energy_sub_bound (convex_Icc (0 : ℝ) 1) (hΓ i hi) (hreg i hi)
      (hbase i hi) (hvalue i hi) (hspeed i hi)
      (show (0 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
      (show (1 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
    rw [hjoin i hi] at he
    simpa only [sub_zero,norm_one,mul_one,dist_eq_norm,norm_sub_rev] using he
  have he := dist_le_range_sum_of_dist_le (f := fun i => energyValue (Γ i 0)) n (fun {i} hi => hstep i hi)
  simpa only [dist_eq_norm,norm_sub_rev,Finset.mul_sum] using he

end WP.Analysis.PainleveGerms.SolutionGerm
