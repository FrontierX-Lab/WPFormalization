import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakReferenceLimit

/-! Explicit endpoint mass for moving coefficients in a shrinking strip of moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {N : ℕ}

theorem moving_limit {μ : Fin N → E → ℝ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ k, Measurable (μ k)) (F : ℝ → Fin N → E → ℝ)
    (hf : ∀ t, NullDerivative r μ (F t))
    (hd : ∀ k y, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, F t k y = q.eval t)
    {p : ℝ → ℝ} (hp : Continuous p) :
    (∀ᶠ s in 𝓝[>] 0, ∀ k, Integrable
      (fun y => deriv (rise s) (μ k y) * (p (μ k y) * F (μ k y) k y))) ∧
    Tendsto (fun s => ∑ k, ∫ y, deriv (rise s) (μ k y) * (p (μ k y) * F (μ k y) k y))
      (𝓝[>] 0) (𝓝 (p 0 * stripMass r μ (F 0))) := by
  let I := Fin (d + 1)
  let g := fun (i : I) (t : ℝ) => p t * slot i t
  have hg (i : I) : Continuous (g i) :=
    hp.mul (Lagrange.basis Finset.univ node i).continuous
  let Z := fun (i : I) (s : ℝ) (k : Fin N) (y : E) =>
    deriv (rise s) (μ k y) * g i (μ k y) * F (node i) k y
  have hi : ∀ᶠ s in 𝓝[>] 0, ∀ i k, Integrable (Z i s k) :=
    eventually_all.mpr fun i => ((hf _).strip_limit hm hr (hg i)).1
  have he (s : ℝ) (k) (y) :
      deriv (rise s) (μ k y) * (p (μ k y) * F (μ k y) k y) = ∑ i : I, Z i s k y := by
    rw [interpolate (f := fun t => F t k y) (hd k y) (μ k y)]
    simp only [Finset.mul_sum, Z, g, mul_assoc]
    rfl
  simp only [he]
  refine ⟨hi.mono (fun s hs k => integrable_finsetSum _ fun i _ => hs i k), ?_⟩
  have hl := tendsto_finsetSum Finset.univ fun i _ =>
    ((hf (node i)).strip_limit hm hr (hg i)).2
  have hmass : ∑ i : I, g i 0 * stripMass r μ (F (node i)) = p 0 * stripMass r μ (F 0) := by
    have hv : Set.InjOn (node (d := d)) (↑(Finset.univ : Finset I)) := by
      intro i _ j _ h
      exact Fin.ext (Nat.cast_injective (R := ℝ) h)
    have hn : node (0 : I) = 0 := by simp [node, I]
    rw [Finset.sum_eq_single_of_mem (0 : I) (Finset.mem_univ _)]
    · have hs : slot (0 : I) 0 = 1 := by
        rw [← hn]
        exact Lagrange.eval_basis_self hv (Finset.mem_univ _)
      rw [hn, show g 0 0 = p 0 by simp [g, hs]]
    intro i _ hne
    have hs : slot i 0 = 0 := by
      conv_lhs => rw [← hn]
      exact Lagrange.eval_basis_of_ne (v := node (d := d)) hne (Finset.mem_univ _)
    simp [g, hs]
  rw [hmass] at hl
  apply hl.congr'
  filter_upwards [hi] with s hs
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun i _ => hs i k).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
