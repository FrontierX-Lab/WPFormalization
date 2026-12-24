import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Algebra.Bilinear

/-! Extend mixed degree estimates from rational ample classes to their real
closure. The divisor space is finite dimensional. The cohomology algebra
may be arbitrary and need not carry a topology. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.NefFoundations

variable {A V X : Type*} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] (f : V →ₗ[ℝ] A)

private theorem continuous_extra_factor (x : X → V) (hx : Continuous x) (z : X → A)
    (hz : ∀ I : A →ₗ[ℝ] ℝ, Continuous fun t => I (z t)) (I : A →ₗ[ℝ] ℝ) :
    Continuous fun t => I (f (x t) * z t) := by
  let e := Module.finBasis ℝ V
  let J := fun i => I.comp (LinearMap.mul ℝ A (f (e i)))
  have he (t : X) :
      I (f (x t) * z t) = ∑ i, e.coord i (x t) * J i (z t) := by
    calc
      _ = I (f (∑ i, e.repr (x t) i • e i) * z t) := by rw [e.sum_repr]
      _ = _ := by
        simp only [J, LinearMap.comp_apply, LinearMap.mul_apply', map_sum, map_smul,
          Finset.sum_mul, smul_mul_assoc, smul_eq_mul, Module.Basis.coord_apply]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((e.coord i).continuous_of_finiteDimensional.comp hx).mul (hz (J i))

private theorem continuous_extra_power (x : X → V) (hx : Continuous x) (z : X → A)
    (hz : ∀ I : A →ₗ[ℝ] ℝ, Continuous fun t => I (z t)) (p : ℕ) :
    ∀ I : A →ₗ[ℝ] ℝ, Continuous fun t => I (f (x t) ^ p * z t) := by
  induction p with
  | zero => simpa only [pow_zero, one_mul] using hz
  | succ p ih =>
    intro I
    simpa only [pow_succ', mul_assoc] using
      continuous_extra_factor f x hx (fun t => f (x t) ^ p * z t) ih I

/-- Every mixed degree of two divisor classes is a continuous function
of the pair, including at the boundary of the ample cone. -/
theorem continuous_actualMixedDegree (I : A →ₗ[ℝ] ℝ) (p q : ℕ) :
    Continuous fun z : V × V => I (f z.1 ^ p * f z.2 ^ q) := by
  refine continuous_extra_power f Prod.fst continuous_fst (fun z => f z.2 ^ q) ?_ p I
  intro J
  simpa only [mul_one] using
    continuous_extra_power f (Prod.snd : V × V → V) continuous_snd (fun _ => 1)
      (fun _ => continuous_const) q J

/-- On the real closure it suffices to compare the three consecutive
intersection numbers on pairs from the original set of divisors. -/
theorem actualNefMixedDegrees_on_closure (I : A →ₗ[ℝ] ℝ) (S : Set V) (d k : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      I (f x ^ (d - (k - 1)) * f y ^ (k - 1)) *
        I (f x ^ (d - (k + 1)) * f y ^ (k + 1)) ≤ I (f x ^ (d - k) * f y ^ k) ^ 2)
    {x y : V} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    I (f x ^ (d - (k - 1)) * f y ^ (k - 1)) *
      I (f x ^ (d - (k + 1)) * f y ^ (k + 1)) ≤ I (f x ^ (d - k) * f y ^ k) ^ 2 := by
  let M (j : ℕ) (z : V × V) := I (f z.1 ^ (d - j) * f z.2 ^ j)
  have hc (j : ℕ) : Continuous (M j) := continuous_actualMixedDegree f I (d - j) j
  have ht : IsClosed {z | M (k - 1) z * M (k + 1) z ≤ M k z ^ 2} :=
    isClosed_le ((hc _).mul (hc _)) ((hc k).pow 2)
  have hmem : (x, y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact closure_minimal (fun z hz => h z.1 hz.1 z.2 hz.2) ht hmem

end WP.NefFoundations
