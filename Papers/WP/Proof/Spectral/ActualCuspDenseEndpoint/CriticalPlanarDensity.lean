import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.AllGenusFiniteAllocation
import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.UniformPlanarAllocationTail
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.CriticalCap

/-! The full critical density is the literal closed cap/Bessel formula.
Its series is identified with the original fixed-allocation limit, not
specified as the desired value of a probabilistic limit. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP.V5.CoefficientsVolume.PlanarCap

def criticalPlanarDensity (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P) (L : ℝ) : ℝ :=
  boundaryFactor y₀ L * (planarCapSeries P G L xCritical).re /
    ((2 * Real.pi ^ 2) * xCritical)

lemma critical_allocation_coefficient (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (if 2 ≤ k then criticalPlanarAllocationDensity P k L else 0) =
      (boundaryFactor y₀ L / ((2 * Real.pi ^ 2) * xCritical)) *
        (boundaryCoefficient P G 0 1 (fun _ => L) k * xCritical ^ k) := by
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk, boundary_coefficient_end P G 0 k (by unfold Stable; omega) L hL]
    unfold criticalPlanarAllocationDensity
    rw [show dimension 0 (k + 1) = k - 2 by unfold dimension; omega, div_pow]
    have hP : (2 * Real.pi ^ 2) ^ (k - 1) =
        (2 * Real.pi ^ 2) ^ (k - 2) * (2 * Real.pi ^ 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    have hX : xCritical ^ k = xCritical ^ (k - 1) * xCritical := by
      calc
        xCritical ^ k = xCritical ^ ((k - 1) + 1) :=
          congrArg (fun m : ℕ => xCritical ^ m) (by omega)
        _ = xCritical ^ (k - 1) * xCritical := pow_succ _ _
    rw [hP, hX]
    field_simp [Analysis.xCritical_pos_parameter.ne', Real.pi_ne_zero]
  · rw [ite_eq_right hk, CapFunctional.first_boundary_low_coefficients P G L k (by omega)]
    simp only [zero_mul, mul_zero]

lemma critical_allocation_hasSum (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L : ℝ) (hL : 0 ≤ L) :
    HasSum (fun k : ℕ => if 2 ≤ k then criticalPlanarAllocationDensity P k L else 0)
      (criticalPlanarDensity P G L) := by
  let E (k : ℕ) := boundaryCoefficient P G 0 1 (fun _ => L) k * xCritical ^ k
  have hs : HasSum (fun j => E (j + 2)) (planarCapSeries P G L xCritical).re := by
    simpa only [E, CapFunctional.first_boundary_cap_coefficient P G L hL] using
      WP.V5.Stage1.OrbitalEndpoint.cap_real_hasSum_closed P G L xCritical hL
        ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩
  have hfull : HasSum E (planarCapSeries P G L xCritical).re := by
    have h := hs.sum_range_add
    simpa only [E, Finset.sum_range_succ, Finset.sum_range_zero,
      CapFunctional.first_boundary_low_coefficients P G L 0 (by norm_num),
      CapFunctional.first_boundary_low_coefficients P G L 1 (by norm_num),
      zero_mul, add_zero, zero_add] using h
  have hm := hfull.mul_left (boundaryFactor y₀ L / ((2 * Real.pi ^ 2) * xCritical))
  convert hm using 1
  · funext k
    exact critical_allocation_coefficient P G k L hL
  · unfold criticalPlanarDensity
    ring

lemma critical_allocation_majorant_from_actual (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (D : ℝ) (N : ℕ)
    (hb : ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n →
      ∀ L ∈ Icc (0 : ℝ) L₀, 0 ≤ planarAllocationDensity P g n k L / (n : ℝ) ∧
        planarAllocationDensity P g n k L / (n : ℝ) ≤ D * singleCapMajorant P 0 k) :
    ∀ k : ℕ, ∀ L ∈ Icc (0 : ℝ) L₀,
      0 ≤ (if 2 ≤ k then criticalPlanarAllocationDensity P k L else 0) ∧
        (if 2 ≤ k then criticalPlanarAllocationDensity P k L else 0) ≤
          D * singleCapMajorant P 0 k := by
  intro k L hL
  by_cases hk : 2 ≤ k
  · simp only [ite_eq_left hk]
    have ht := fixed_allocation_moving_limit P G 2 k hk L₀ hL₀ id tendsto_id
      (fun _ => L) (fun _ => hL)
    have hlim : Tendsto (fun n : ℕ => planarAllocationDensity P 2 n k L / (n : ℝ))
        atTop (𝓝 (criticalPlanarAllocationDensity P k L)) := by
      simpa only [sub_add_cancel, zero_add, id_eq] using
        ht.add_const (criticalPlanarAllocationDensity P k L)
    have he : ∀ᶠ n in atTop, 0 ≤ planarAllocationDensity P 2 n k L / (n : ℝ) ∧
        planarAllocationDensity P 2 n k L / (n : ℝ) ≤ D * singleCapMajorant P 0 k := by
      filter_upwards [eventually_ge_atTop (max N k)] with n hn
      exact hb 2 (by norm_num) n (by omega) k hk (by omega) L hL
    exact ⟨ge_of_tendsto hlim (he.mono fun _ h => h.1),
      le_of_tendsto hlim (he.mono fun _ h => h.2)⟩
  · simp only [singleCapMajorant, ite_eq_right hk, mul_zero, le_refl, and_self]

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
